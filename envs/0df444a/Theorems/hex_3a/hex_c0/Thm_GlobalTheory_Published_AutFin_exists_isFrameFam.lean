-- Prove2me | Theorems.hex_3a.hex_c0.Thm_GlobalTheory_Published_AutFin_exists_isFrameFam
-- name    : GlobalTheory.Published.AutFin.exists_isFrameFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:28:39.494164+00:00
-- url     : https://prove2.me/theorems/3ac0486a-1ab1-529f-adaa-e1b85b036192
-- title:
--   Aut Fin: exists is Frame Fam
-- statement:
--   The Aut Fin construction uses the exists is Frame Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HarishChandraFinite.lean#L98-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/HarishChandraFinite.lean#L98-L121

import Mathlib
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published.AutFin
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.Published.AutFin.exists_isFrameFam (hV : V.SigOK) : ∃ ε fr, IsFrameFam V ε fr := by sorry
