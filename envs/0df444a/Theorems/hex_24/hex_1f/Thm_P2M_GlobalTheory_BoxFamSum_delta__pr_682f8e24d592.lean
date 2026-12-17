-- Prove2me | Theorems.hex_24.hex_1f.Thm_P2M_GlobalTheory_BoxFamSum_delta__pr_682f8e24d592
-- name    : P2M_GlobalTheory_BoxFamSum_delta__pr_682f8e24d592
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:38.169909+00:00
-- url     : https://prove2.me/theorems/241f1df1-c63d-5330-8f0d-4d6a6b83e81f
-- title:
--   P2 M Global Theory Box Fam Sum delta  pr 682f8e24d592: P2 M Global Theory Box Fam Sum delta  pr 682f8e24d592
-- statement:
--   The P2 M Global Theory Box Fam Sum delta  pr 682f8e24d592 construction uses the P2 M Global Theory Box Fam Sum delta  pr 682f8e24d592 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxFamilyProductDegeneration.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoxFamilyProductDegeneration.lean#L42-L50

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_86.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegeneration
import Theorems.hex_b8.hex_17.Thm_P2M_GlobalTheory_BoxFamily_delta__pr_9a963b6790ce
import Theorems.hex_e8.hex_8c.Thm_P2M_GlobalTheory_FamFieldPull_delta__pr_4069ff2bfa03

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.BoxFamSum
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem P2M_GlobalTheory_BoxFamSum_delta__pr_682f8e24d592 {D D₁ : DegPre R} {p : D.P.A ⟶ D₁.P.A} [IsMonHom p] {q : D.X →+ D₁.X}
    (hc : ∀ x, D.c x ≫ p = D₁.c (q x)) (k : ℕ) (α mu : D.X) (a : Fin 4 ⊕ Fin 4) :
    DegPre.deltaφ D F k α mu a ≫ p.left = (TF (R := R) F ◁ p).left ≫ DegPre.deltaφ D₁ F k (q α) (q mu) a := by sorry

alias «GlobalTheory».«BoxFamSum».«deltaφ_pr» := P2M_GlobalTheory_BoxFamSum_delta__pr_682f8e24d592
