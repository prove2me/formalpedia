-- Prove2me | Theorems.hex_14.hex_48.Thm_LocMassOrdLat_exists_scale
-- name    : LocMassOrdLat.exists_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:51:36.352412+00:00
-- url     : https://prove2.me/theorems/1448b612-3b86-5dd7-9e08-32b29b9fe2c2
-- title:
--   Loc Mass Ord Lat: exists scale
-- statement:
--   The Loc Mass Ord Lat construction uses the exists scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/LatCpt.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/LatCpt.lean#L101-L110

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_59.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_LatCpt
import Theorems.hex_95.hex_82.Thm_LocMassOrdSF_finDim_FE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdLat
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix Filter
open scoped TensorProduct
attribute [local instance] LocMassOrdSF.finDim_FE LocMassOrdSF.isModTop_tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem LocMassOrdLat.exists_scale {ι : Type} [Finite ι] {W : Type} [AddCommGroup W] [Module (Fv F v) W]
    [TopologicalSpace W] [ContinuousSMul (Fv F v) W] {L : Set W} (hL : L ∈ 𝓝 (0 : W))
    (e : ι → W) : ∃ t : Fv F v, t ≠ 0 ∧ ∀ i, t • e i ∈ L := by sorry
