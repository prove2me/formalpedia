-- Prove2me | Theorems.hex_18.hex_26.Thm_GlobalTheory_CompanionTheory_EmbBridge_norm_lt_one
-- name    : GlobalTheory.CompanionTheory.EmbBridge.norm_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:03:32.369796+00:00
-- url     : https://prove2.me/theorems/1826295e-f07d-5578-afb4-d3e337a54c41
-- title:
--   Emb Bridge: norm lt one
-- statement:
--   The Emb Bridge construction uses the norm lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGaloisEmbeddingExtension.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGaloisEmbeddingExtension.lean#L29-L40

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
import Definitions.hex_6d.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EmbBridge
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EmbBridge.norm_lt_one (w : HeightOneSpectrum (𝓞 E)) (φ : w.adicCompletion E →+* Om l) (hφ : Continuous φ)
    (x : w.adicCompletion E) (hx : Valued.v x < 1) : ‖φ x‖ < 1 := by sorry
