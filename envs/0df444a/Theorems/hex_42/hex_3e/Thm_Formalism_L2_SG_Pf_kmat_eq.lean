-- Prove2me | Theorems.hex_42.hex_3e.Thm_Formalism_L2_SG_Pf_kmat_eq
-- name    : Formalism.L2.SG.Pf.kmat_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:50:28.262253+00:00
-- url     : https://prove2.me/theorems/423efc68-a6ae-52f2-be6d-d4053c35b14c
-- title:
--   Pf: kmat eq
-- statement:
--   The Pf construction uses the kmat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L206-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormalizingConstantEq.lean#L206-L231

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)

theorem Formalism.L2.SG.Pf.kmat_eq {u u' : D.what₂.Word} (hd : DimTie (X := X) u) (hd' : DimTie (X := X) u')
    (K : CM (Y.cs u') →L[ℂ] CM (Y.cs u))
    (hK : ∀ (T : Cu X u Y.hK) (T' : Cu X u' Y.hK),
      Kform X u u' Y.hK (Y.Dt u) (Y.Dt u') (Y.FN u) (Y.FN u') T T' =
        ⟪K (sharp Y.hK (Y.cs u') T'), sharp Y.hK (Y.cs u) T⟫_ℂ) :
    Kmat (sOf hF) u u' = tr (hF.shBij u) (hF.shBij u') K := by sorry
