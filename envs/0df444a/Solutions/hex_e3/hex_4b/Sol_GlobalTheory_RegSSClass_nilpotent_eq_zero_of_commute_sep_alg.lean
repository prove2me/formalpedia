-- Prove2me | solution 1 for GlobalTheory.RegSSClass.nilpotent_eq_zero_of_commute_sep_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:43:34.161355+00:00
-- url     : https://prove2.me/submissions/20944b5a-6ede-4d61-9cf2-61fcc677627a

import Mathlib
set_option autoImplicit false

theorem solution {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {A N : Matrix (Fin n) (Fin n) K} (hA : A.charpoly.Separable) (hN : IsNilpotent N) (hc : Commute A N) :
    N = 0 := by
  set f : Module.End K (Fin n → K) := Matrix.toLin' A with hf
  set g : Module.End K (Fin n → K) := Matrix.toLin' N with hg
  have hfc : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hcomm : Commute f g := by
    exact hc.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n))
  have hgn : IsNilpotent g := hN.map (Matrix.toLinAlgEquiv' (R := K) (n := Fin n))
  have hW : ∀ μ : K, f.maxGenEigenspace μ ≤ LinearMap.ker g := by
    intro μ
    set W := f.maxGenEigenspace μ
    have hmaps : Set.MapsTo g W W := Module.End.mapsTo_maxGenEigenspace_of_comm hcomm μ
    set g' := g.restrict hmaps
    have hg'n : IsNilpotent g' := Module.End.isNilpotent.restrict hmaps hgn
    have hd : Module.finrank K W ≤ 1 := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, hfc]
      exact Polynomial.rootMultiplicity_le_one_of_separable hA μ
    have hpow : g' ^ Module.finrank K W = 0 := by
      have := LinearMap.aeval_self_charpoly g'
      rwa [hg'n.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at this
    have h1 : g' ^ 1 = 0 := pow_eq_zero_of_le hd hpow
    intro v hv
    have := LinearMap.congr_fun h1 ⟨v, hv⟩
    simp only [pow_one, LinearMap.zero_apply] at this
    rw [LinearMap.mem_ker]
    have := congrArg Subtype.val this
    exact this
  have htop : LinearMap.ker g = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    exact iSup_le hW
  have : g = 0 := LinearMap.ker_eq_top.mp htop
  exact Matrix.toLin'.injective (by rw [← hg, this, map_zero])
