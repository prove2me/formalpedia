-- Prove2me | Theorems.hex_3c.hex_83.Thm_P2M_GlobalTheory_VacKInf_LeviFix_compAt_adj__2a62941795c7
-- name    : P2M_GlobalTheory_VacKInf_LeviFix_compAt_adj__2a62941795c7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:01:04.525273+00:00
-- url     : https://prove2.me/theorems/3c830648-6ecb-5c94-8e18-d0ac67a40bee
-- title:
--   P2 M Global Theory Vac KInf Levi Fix comp At adj  2a62941795c7: P2 M Global Theory Vac KInf Levi Fix comp At adj  2a62941795c7
-- statement:
--   The P2 M Global Theory Vac KInf Levi Fix comp At adj  2a62941795c7 construction uses the P2 M Global Theory Vac KInf Levi Fix comp At adj  2a62941795c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussMulUnitary.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussMulUnitary.lean#L19-L24

import Mathlib
import Definitions.hex_97.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacOfMemFockA
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_8c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussMulUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacKInf GlobalTheory.VacKInf.LeviFix
variable {D : D7}

theorem P2M_GlobalTheory_VacKInf_LeviFix_compAt_adj__2a62941795c7 {θ : InfFam D} (hθ : IsInfFam θ) (τ : D.what₂.Tau) {m n : ℕ} (x : Mx D m n) :
    compAt θ τ (adj x) = (compAt θ τ x)ᴴ := by sorry

alias «GlobalTheory».«VacKInf».«LeviFix».«compAt_adj'» := P2M_GlobalTheory_VacKInf_LeviFix_compAt_adj__2a62941795c7
