-- Prove2me | Theorems.hex_24.hex_b4.Thm_P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563
-- name    : P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:56.543227+00:00
-- url     : https://prove2.me/theorems/24b40b46-d845-5af0-9bf3-7d8cf3f2ecc2
-- title:
--   P2 M Global Theory Mom T Th Shape conj P conj P  2dc8c639a563: P2 M Global Theory Mom T Th Shape conj P conj P  2dc8c639a563
-- statement:
--   The P2 M Global Theory Mom T Th Shape conj P conj P  2dc8c639a563 construction uses the P2 M Global Theory Mom T Th Shape conj P conj P  2dc8c639a563 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaMovedCosetIndicatorVacuumShape.lean#L146-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ThetaMovedCosetIndicatorVacuumShape.lean#L146-L148

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
variable [StarRing E]

theorem P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563 (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry

alias «GlobalTheory».«MomT».«ThShape».«conjP_conjP'» := P2M_GlobalTheory_MomT_ThShape_conjP_conjP__2dc8c639a563
