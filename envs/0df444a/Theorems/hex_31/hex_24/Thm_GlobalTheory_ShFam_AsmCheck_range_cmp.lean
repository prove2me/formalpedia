-- Prove2me | Theorems.hex_31.hex_24.Thm_GlobalTheory_ShFam_AsmCheck_range_cmp
-- name    : GlobalTheory.ShFam.AsmCheck.range_cmp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:53.868346+00:00
-- url     : https://prove2.me/theorems/3124a71a-df9e-5c63-a5e9-55ce622c22ce
-- title:
--   Asm Check: range cmp
-- statement:
--   The Asm Check construction uses the range cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingCompatHeq.lean#L142-L151

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_a2.hex_60.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotRedDouble
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_a3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKeySectionUnifStatement
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_ZM_FormsFamily_range_cmp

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

theorem GlobalTheory.ShFam.AsmCheck.range_cmp {P : FormsOver K R k} (hP : FormsAre h t K R k P) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j) :
    Set.range (fun (f : P.Cusp j w) i => P.cmp j w i f) =
      Set.range (fun (f : (recB h.toLawsCore).Cusp j w) i => cmpAt h t k hj w.n i f.1) := by sorry
