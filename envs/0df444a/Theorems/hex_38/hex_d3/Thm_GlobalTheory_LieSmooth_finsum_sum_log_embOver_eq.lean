-- Prove2me | Theorems.hex_38.hex_d3.Thm_GlobalTheory_LieSmooth_finsum_sum_log_embOver_eq
-- name    : GlobalTheory.LieSmooth.finsum_sum_log_embOver_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:08:19.978483+00:00
-- url     : https://prove2.me/theorems/38d35ff2-bd95-5316-9eec-e8f97ba4e4ea
-- title:
--   Lie Smooth: finsum sum log emb Over eq
-- statement:
--   The Lie Smooth construction uses the finsum sum log emb Over eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaExtensionEmbeddings.lean#L23-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductFormulaExtensionEmbeddings.lean#L23-L48

import Mathlib
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_25.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumLogEmbeddingAddFinsumLogAdicAbvEqZero
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieSmooth

theorem GlobalTheory.LieSmooth.finsum_sum_log_embOver_eq : ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] (φ : F →+* K) (a : K), a ≠ 0 → (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ θ : EmbOver φ, Real.log ((extOf v).w (θ.1 a))).Finite ∧ ∑ᶠ v : HeightOneSpectrum (𝓞 F), ∑ θ : EmbOver φ, Real.log ((extOf v).w (θ.1 a)) = -∑ σ : K →+* ℂ, Real.log ‖σ a‖ := by sorry
