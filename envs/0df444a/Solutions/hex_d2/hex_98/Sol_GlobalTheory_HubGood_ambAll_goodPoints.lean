-- Prove2me | solution 1 for GlobalTheory.HubGood.ambAll_goodPoints
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:33.951293+00:00
-- url     : https://prove2.me/submissions/ceeee200-daf2-4490-b877-693d6de05fc4

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_ff.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientFiltrationEveryDeclarationStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientDualCrystallineAndPureOfDecompStatement
import Definitions.hex_71.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2OfDecompositionStatement
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecompositionStatement
import Definitions.hex_7e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientConditionsAtGood
import Theorems.hex_57.hex_b6.Thm_Formalism_MainNotions_LargeLevelLemmas_zgoodSubsetZ
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_T_admG2_of_decomposition
import Theorems.hex_53.hex_62.Thm_GlobalTheory_T_ambientDual_crystalline_and_pure_of_decomp
import Theorems.hex_8d.hex_4b.Thm_GlobalTheory_T_ambientFiltration_every_declaration
import Theorems.hex_85.hex_99.Thm_GlobalTheory_T_ambientJumpBlock_of_admissibleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.HubGood
theorem solution : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (L : SizeData₂ D) (X : KillingConditions.HubData D), AdmissibleParameterJ.DeRhamFamilyAway D → AdmissibleParameterJ.ConclusionJa D → AdmissibleParameterJ.jcCondition L → GlobalTheory.PtCore.PtFam D X.r X.ρ → ∀ i : D.nd.Loc, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, EmbeddingTypes.ambT2 (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambW (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambFil (D := D) i (X.r i) (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambBlock (D := D) i (X.r i) (X.ρ i) π := by
  intro hF D L X hG hJa hJc hX i hl π hπ
  have hZ := LargeLevelLemmas.zgoodSubsetZ i hπ
  have hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition (D := D) i (X.r i) (X.ρ i) π := by
    obtain ⟨e, he⟩ := (hX.compl i π hZ).rho
    exact ⟨e, fun g u => he g u⟩
  have h0 : D.nd.l i ≠ D.host.g 0 := fun h => hl (by simp [TwistedPlaces.gset, h])
  have h1 : D.nd.l i ≠ D.host.g 1 := fun h => hl (by simp [TwistedPlaces.gset, h])
  have hg2 := GlobalTheory.T.admG2_of_decomposition hF D L hG hJa hJc i (X.r i) (X.ρ i) π (hX.good i) h0 h1 hZ hd
  have hWT := GlobalTheory.T.ambientDual_crystalline_and_pure_of_decomp D i (X.r i) (X.ρ i) π (X.dc i) hg2 hd
  exact ⟨hWT.2, hWT.1, GlobalTheory.T.ambientFiltration_every_declaration D i (X.r i) (X.ρ i) π (X.dc i), GlobalTheory.T.ambientJumpBlock_of_admissibleDecomposition D i (X.r i) (X.ρ i) π hd⟩
