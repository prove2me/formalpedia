-- Prove2me | Theorems.hex_16.hex_de.Thm_GlobalTheory_TorusExt_relations_are_functions
-- name    : GlobalTheory.TorusExt.relations_are_functions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:54:42.156193+00:00
-- url     : https://prove2.me/theorems/16de8b5d-8950-49cf-90a8-f0ca60918e4b
-- title:
--   Torus Ext: relations are functions
-- statement:
--   The Torus Ext construction uses the relations are functions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RelationsAreFunctions.lean#L190-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/RelationsAreFunctions.lean#L190-L224

import Mathlib
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}

theorem GlobalTheory.TorusExt.relations_are_functions (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
    (hB : D.TauBimult) (F : Type) [Field F] [Algebra (FractionRing R) F] :
    letI := gtGroup D F
    (∀ g g' : GtPtF D F, g.b = g'.b → (∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (g.s χ) (g'.s χ)) → g = g') ∧
    ((∀ g g' g'' : GtPtF D F, g.IsAdd g' g'' ↔ g'' = g + g') ∧ (∀ g : GtPtF D F, g.IsZero ↔ g = 0) ∧
      ∀ (k : ℕ) (g h : GtPtF D F), GtPtF.IsNsmul k g h ↔ h = k • g) ∧
    ((∀ (y : D.X) (g : GtPtF D F), GtPtF.IsIota y g ↔ g = iota hB F y) ∧
      (∀ g : GtPtF D F, gtProj D F g = Additive.ofMul g.b) ∧
      (0 : GtPtF D F).b = 1 ∧ ∀ g g' : GtPtF D F, (g + g').b = g.b * g'.b) ∧
    (∀ k : ℕ, Equivalence (QkPt.Equiv D F (k := k)) ∧ (∀ p p' : QkPt D F k, ∃ r, QkAdd p p' r) ∧
      ∀ p p' q q' r r' : QkPt D F k, QkPt.Equiv D F p q → QkPt.Equiv D F p' q' → QkAdd p p' r →
        (QkAdd q q' r' ↔ QkPt.Equiv D F r r')) ∧
    (∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O),
      letI := gtModule hG oa F
      (∀ (a : O) (g g' : GtPtF D F), GtAct oa a g g' ↔ g' = a • g) ∧
      (∀ (a : O) (y : D.X), iota hB F (a • y) = a • iota hB F y) ∧
      (∀ (a : O) (g : GtPtF D F), (a • g).b = g.b ≫ oa.onB.act a) ∧
      ∀ (k : ℕ) (a : O), (∀ p : QkPt D F k, ∃ r, QkAct oa a p r) ∧
        ∀ p q r r' : QkPt D F k, QkPt.Equiv D F p q → QkAct oa a p r → (QkAct oa a q r' ↔ QkPt.Equiv D F r r')) ∧
    ∀ (F' : Type) [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F'),
      f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F' → ∀ k : ℕ,
      (∀ p : QkPt D F k, ∃! p' : QkPt D F' k, QkExt f p p') ∧
      (∀ (p q : QkPt D F k) (p' q' : QkPt D F' k), QkExt f p p' → QkExt f q q' → QkPt.Equiv D F p q →
        QkPt.Equiv D F' p' q') ∧
      (∀ (p q r : QkPt D F k) (p' q' r' : QkPt D F' k), QkExt f p p' → QkExt f q q' → QkExt f r r' → QkAdd p q r →
        QkAdd p' q' r') ∧
      ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.X] (oa : D.OAct O) (a : O) (p r : QkPt D F k)
        (p' r' : QkPt D F' k), QkExt f p p' → QkExt f r r' → QkAct oa a p r → QkAct oa a p' r' := by sorry
