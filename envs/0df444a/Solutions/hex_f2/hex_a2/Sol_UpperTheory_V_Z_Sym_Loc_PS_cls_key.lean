-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.cls_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:30:49.687378+00:00
-- url     : https://prove2.me/submissions/ced0d6b9-ebd1-498f-b623-4138b4e13f98

import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_22.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QuadraticTorusFixedVerticesFinite
import Definitions.hex_ff.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsLatticeIffFixedPointQuadraticTorus
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_NotEvenIrr
import Theorems.hex_c0.hex_2f.Thm_UpperTheory_V_Z_Sym_Loc_PS_cls_eq
import Theorems.hex_7c.hex_63.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_ml
import Theorems.hex_9f.hex_77.Thm_UpperTheory_V_Z_Sym_Loc_PS_fix_uniq
import Theorems.hex_b6.hex_19.Thm_UpperTheory_V_Z_Sym_Loc_PS_nU_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
variable [IsDomain O] [IsDiscreteValuationRing O] {Δ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (L : IsLoc O Δ) {t t' : Kˣ} {S S' : Set (Etau K τ)} (h : S ∈ Gs O τ t 1) (h' : S' ∈ Gs O τ t' 1)
    (e : cls τ S = cls τ S') : ∃ (s : Kˣ) (ε : Oˣ), S = ml (sc τ s) S' ∧ (t' : K) = algebraMap O K ε * (s : K) ^ 2 * t := by
  obtain ⟨s, hs⟩ := cls_eq e
  obtain ⟨h, c, -, hg⟩ := h
  have h1 : IsFixP O τ (t' / (s : K) ^ 2) S := by
    rw [hs]
    refine fix_ml _ ?_
    rw [nU_sc, Units.val_pow_eq_pow_val, div_mul_cancel₀ _ (pow_ne_zero _ s.ne_zero)]
    exact h'.1
  obtain ⟨ε, hε⟩ := fix_uniq L hg h h1 t.ne_zero (div_ne_zero t'.ne_zero (pow_ne_zero _ s.ne_zero))
  refine ⟨s, ε, hs, ?_⟩
  rw [div_eq_iff (pow_ne_zero _ s.ne_zero)] at hε
  rw [hε]; ring
end UpperTheory.V.Z.Sym.Loc.PS
