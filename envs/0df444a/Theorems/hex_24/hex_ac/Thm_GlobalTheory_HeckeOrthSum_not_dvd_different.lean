-- Prove2me | Theorems.hex_24.hex_ac.Thm_GlobalTheory_HeckeOrthSum_not_dvd_different
-- name    : GlobalTheory.HeckeOrthSum.not_dvd_different
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:24.360661+00:00
-- url     : https://prove2.me/theorems/24acc898-c8e7-52f7-9c3c-7d30783c02a2
-- title:
--   Hecke Orth Sum: not dvd different
-- statement:
--   The Hecke Orth Sum construction uses the not dvd different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteAtSubgroup.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteAtSubgroup.lean#L15-L27

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_b3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorOffDifferent
import Definitions.hex_31.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteAtSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeOrthSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeOrthSum.not_dvd_different (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) :
    ¬ P.asIdeal ∣ differentIdeal (𝓞 D.host.F) (𝓞 D.host.E) := by sorry
