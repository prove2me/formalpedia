-- Prove2me | Theorems.hex_2b.hex_cc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityLocal_affine
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal_affine
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T18:25:42.41597+00:00
-- url     : https://prove2.me/theorems/2bccba34-fb85-5838-a089-69b98da4d9e4
-- title:
--   HodgeComputer lemma: cechDeRham purityLocal affine
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal_affine` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityLocal.lean

import Definitions.hex_b5.hex_59.Def_HodgeComputerFormal_CechDeRham_PurityLocal_Prep

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u v

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityLocal_affine
    {K : Type u} [Field K] [CharZero K]
    {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K))
    (hTop : IsAffineOpen (⊤ : X.Opens))
    {c : ℕ} (t : Fin c → Sec sX ⊤)
    (hreg : IsPermRegular (Sec sX ⊤) t) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    {U : X.Opens} (hUeq : U = basicOpenSup sX t)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) := by
  sorry
