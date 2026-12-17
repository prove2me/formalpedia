-- Prove2me | solution 1 for GlobalTheory.ShFam.AsmCheck.level_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:43.457045+00:00
-- url     : https://prove2.me/submissions/2a17425b-c036-4b87-b992-1f9ac2f1c217

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_95.hex_c3.Thm_GlobalTheory_RepUniq_LocCoord_same
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.AsmCheck
variable {D : D7} {A : Amb D}
variable {T : Top D} {h : LawsP T} {F : SrcFam (ambOf T.Q h.pins.1)} {t : ParTie T.Q h.pins.1 F}
  {L : CmList (ambOf T.Q h.pins.1)} {C : CxSt D.what₂.LL} {K : CutSt C} {R : ResSt C}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {k : Kits F L C jC ng}
include t
namespace GlobalTheory.ShFam.AsmCheck
theorem _root_.solution : T.Q.l = F.κg.l :=
  congrArg Sigma.fst (t.same 1 ⟨le_rfl, le_trans one_le_two D.R.two_le_m⟩)
end GlobalTheory.ShFam.AsmCheck
