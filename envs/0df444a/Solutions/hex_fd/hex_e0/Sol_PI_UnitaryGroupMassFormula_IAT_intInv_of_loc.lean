-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.intInv_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:00:03.422649+00:00
-- url     : https://prove2.me/submissions/4c0cd265-f3b3-4e57-9185-1e18267d367f

import Definitions.hex_e8.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_NatNotMemPv
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Definitions.hex_7c.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntInvOfLoc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_e3.hex_32.Thm_PI_UnitaryGroupMassFormula_IAT_coord_mem
import Theorems.hex_1e.hex_df.Thm_PI_UnitaryGroupMassFormula_IAT_nat_not_mem_Pv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.UG
variable {D : D7} {u : D.what₂.Word}
theorem solution (A : AtTTied u) (w : D.what₂.places.Pl) (hw : Formalism.MainNotions.product_first_zeroth_parts.OverT D u w)
    (hseen : (D.fm u).seenP w = true) (v : (D.mem u).A.vT) {n : ℕ} {X Y : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    (Bx By g : GL (Fin n) D.host.E)
    (hBx : IsLocBasis (D.mem u).A.T (X : Set (Fin n → D.host.E)) Bx)
    (hBy : IsLocBasis (D.mem u).A.T (Y : Set (Fin n → D.host.E)) By)
    (h1 : Y ≤ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X))
    (h2 : mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X ≤ Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) Y) :
    IntInv w (atInf (embT D) ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v) *
      atInf (embT D) ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v) *
      atInf (embT D) (By : Matrix (Fin n) (Fin n) D.host.E) ((D.fm u).tauOf w v)) := by
  have hT1 : ¬ (D.mem u).A.T ∣ 1 := (D.mem u).A.T_prime.not_dvd_one
  have hcol : ∀ (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (B : GL (Fin n) D.host.E),
      IsLocBasis (D.mem u).A.T (L : Set (Fin n → D.host.E)) B → ∀ b : Fin n, ∃ s : ℕ,
        ¬ (D.mem u).A.T ∣ s ∧
          (s : D.host.E) • ((B : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1) ∈ L := by
    intro L B hB b
    refine (hB _).mpr ⟨1, hT1, fun a => ?_⟩
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Nat.cast_one, one_mul]
    by_cases h : a = b
    · subst h
      rw [Pi.single_eq_same]
      exact ⟨1, map_one _⟩
    · rw [Pi.single_eq_of_ne h]
      exact ⟨0, map_zero _⟩
  have hprime : ∀ (t : 𝓞 D.host.E) (s : ℕ), t ∉ A.Pv v → ¬ (D.mem u).A.T ∣ s →
      t * (s : 𝓞 D.host.E) ∉ A.Pv v := by
    intro t s ht hs hmem
    rcases (inferInstance : (A.Pv v).IsPrime).mem_or_mem hmem with h | h
    · exact ht h
    · exact nat_not_mem_Pv A v s hs h
  have hsmul : ∀ (t : 𝓞 D.host.E) (s : ℕ) (z : Fin n → D.host.E),
      (t * (s : 𝓞 D.host.E)) • z = t • ((s : D.host.E) • z) := by
    intro t s z
    rw [mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hN : ∀ a b, embT D ((D.fm u).tauOf w v)
      ((((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (By : Matrix (Fin n) (Fin n) D.host.E)) a b) ∈ bwA_Ow D w := by
    intro a b
    obtain ⟨s, hs, hsY⟩ := hcol Y By hBy b
    obtain ⟨t, ht, htm⟩ : ∃ t ∈ (A.Pv v).primeCompl, t • ((s : D.host.E) •
        ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) ∈
        mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X := h1 hsY
    obtain ⟨x', hx', hgx⟩ := Submodule.mem_map.mp htm
    have hgx' : (g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x' = t • ((s : D.host.E) •
        ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) := hgx
    have hx'eq : x' = (t * (s : 𝓞 D.host.E)) •
        (((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
          ((By : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) := by
      calc x' = ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
            ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x') := by
              rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        _ = _ := by rw [hgx', Matrix.mulVec_smul, Matrix.mulVec_smul, hsmul]
    have hmemX := hx'eq ▸ hx'
    have hc := coord_mem A w hw hseen v hBx _ _ (hprime t s ht hs) hmemX a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hc
    exact hc
  have hN' : ∀ a b, embT D ((D.fm u).tauOf w v)
      ((((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (g : Matrix (Fin n) (Fin n) D.host.E) *
        (Bx : Matrix (Fin n) (Fin n) D.host.E)) a b) ∈ bwA_Ow D w := by
    intro a b
    obtain ⟨s, hs, hsX⟩ := hcol X Bx hBx b
    have hm : (g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ ((s : D.host.E) •
        ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) ∈
        mulLat (g : Matrix (Fin n) (Fin n) D.host.E) X := Submodule.mem_map_of_mem hsX
    obtain ⟨t, ht, htY⟩ : ∃ t ∈ (A.Pv v).primeCompl, t • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((s : D.host.E) • ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1))) ∈ Y := h2 hm
    have heq : (t * (s : 𝓞 D.host.E)) • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1)) =
        t • ((g : Matrix (Fin n) (Fin n) D.host.E) *ᵥ
        ((s : D.host.E) • ((Bx : Matrix (Fin n) (Fin n) D.host.E) *ᵥ Pi.single b 1))) := by
      rw [hsmul, Matrix.mulVec_smul]
    rw [← heq] at htY
    have hc := coord_mem A w hw hseen v hBy _ _ (hprime t s ht hs) htY a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hc
    exact hc
  have hprod : ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      (By : Matrix (Fin n) (Fin n) D.host.E) *
      (((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
        (g : Matrix (Fin n) (Fin n) D.host.E) * (Bx : Matrix (Fin n) (Fin n) D.host.E)) = 1 := by
    simp [mul_assoc]
  refine ⟨(((By⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *
      (g : Matrix (Fin n) (Fin n) D.host.E) * (Bx : Matrix (Fin n) (Fin n) D.host.E)).map
        (embT D ((D.fm u).tauOf w v)), ?_, ?_, ?_⟩
  · show ((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      (By : Matrix (Fin n) (Fin n) D.host.E).map (embT D ((D.fm u).tauOf w v)) * _ = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hprod,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · intro a b
    show (((Bx⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      ((g⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E).map
        (embT D ((D.fm u).tauOf w v)) *
      (By : Matrix (Fin n) (Fin n) D.host.E).map (embT D ((D.fm u).tauOf w v))) a b ∈ bwA_Ow D w
    rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
    exact hN a b
  · intro a b
    exact hN' a b
