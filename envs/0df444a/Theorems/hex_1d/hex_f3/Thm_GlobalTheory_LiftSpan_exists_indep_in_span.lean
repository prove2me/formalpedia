-- Prove2me | Theorems.hex_1d.hex_f3.Thm_GlobalTheory_LiftSpan_exists_indep_in_span
-- name    : GlobalTheory.LiftSpan.exists_indep_in_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:06:22.336558+00:00
-- url     : https://prove2.me/theorems/1df38b49-5af8-5814-8540-3cac74c4cd19
-- title:
--   Lift Span: exists indep in span
-- statement:
--   The Lift Span construction uses the exists indep in span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftsSpanOfClassSumsSpan.lean#L118-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftsSpanOfClassSumsSpan.lean#L118-L141

import Mathlib
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapOfOfPtIdent
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_e4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsIndependentAndSpan
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfClassSumsSpan
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LiftSpan
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.OneMapTuples GlobalTheory.OneMapAll GlobalTheory.FieldBC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  {κ : WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : (R.MW i (sg0 D A)).Vec}
  {ι : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
  {x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ}
set_option maxHeartbeats 1000000

theorem GlobalTheory.LiftSpan.exists_indep_in_span (hT : LawsJ T) (hn : κ.n = (Vc D i).rank) {O : OMDat T.toCore R i Unit fun _ => A.μ0}
    (hP : O.Pins κ v₀ ι x₀) (hspan : ClassSumsSpan O κ) {cc : (T.U ((i : ℕ) + 1) O.s0).Comp → ℂ} {ph : ℂ}
    (hrow : O.OneMapOf κ v₀ cc ph) :
    ∃ φ : Fin (Module.finrank T.Q.c.F (T.cuspA ((i : ℕ) + 1) (wtA κ) κ.n)) → AutQ (Wc D i) → ℂ,
      LinearIndependent ℂ φ ∧ ∀ l, φ l ∈ Submodule.span ℂ (Set.range (liftQ R i v₀ A.μ0)) := by sorry
