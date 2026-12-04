-- Prove2me | Theorems.hex_3b.hex_e7.Thm_GlobalTheory_ValConstOfPowEq_eval_constUnit_id
-- name    : GlobalTheory.ValConstOfPowEq.eval_constUnit_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:24:15.173017+00:00
-- url     : https://prove2.me/theorems/3be7892c-e261-5649-9f31-7fdf5444b8eb
-- title:
--   Val Const Of Pow Eq: eval const Unit id
-- statement:
--   The Val Const Of Pow Eq construction uses the eval const Unit id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L263-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L263-L268

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}

theorem GlobalTheory.ValConstOfPowEq.eval_constUnit_id {C : Type} [Field C] (c : Cˣ) :
    (Scheme.ΓSpecIso (.of C)).hom.hom
      ((res (le_top : (⊤ : (Spec (.of C)).Opens) ≤ ⊤) (constUnit (𝟙 (Spec (.of C))) c) :
        Γ(Spec (.of C), ⊤)ˣ) : Γ(Spec (.of C), ⊤)) = c := by sorry
