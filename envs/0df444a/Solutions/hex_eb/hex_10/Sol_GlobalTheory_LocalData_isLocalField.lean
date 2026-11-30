-- Prove2me | solution 1 for GlobalTheory.LocalData.isLocalField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:27:35.442507+00:00
-- url     : https://prove2.me/submissions/f0f3fe0c-263d-4e4a-a374-04240f7cb064

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_96.hex_09.Thm_GlobalTheory_AdelicUnitaryTop_properSpace_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalData
theorem _root_.solution : letI := complRel p; IsNonarchimedeanLocalField (p.adicCompletion F) := by
  letI := complRel p
  haveI : (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))).Compatible :=
    Valuation.Compatible.ofValuation _
  haveI := GlobalTheory.AdelicUnitaryTop.properSpace_adicCompletion F p
  haveI : IsValuativeTopology (p.adicCompletion F) :=
    IsValuativeTopology.of_mem_nhds_zero_iff_vle
      (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ))) Valued.mem_nhds_zero
  haveI : ValuativeRel.IsNontrivial (p.adicCompletion F) := by
    rw [ValuativeRel.isNontrivial_iff_isNontrivial
      (Valued.v : Valuation (p.adicCompletion F) (WithZero (Multiplicative ℤ)))]
    infer_instance
  exact {}
end GlobalTheory.LocalData
