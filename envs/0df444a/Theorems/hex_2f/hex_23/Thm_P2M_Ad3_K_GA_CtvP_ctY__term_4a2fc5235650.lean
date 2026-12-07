-- Prove2me | Theorems.hex_2f.hex_23.Thm_P2M_Ad3_K_GA_CtvP_ctY__term_4a2fc5235650
-- name    : P2M_Ad3_K_GA_CtvP_ctY__term_4a2fc5235650
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:37.075979+00:00
-- url     : https://prove2.me/theorems/2f23ac69-eb8d-54e6-ba52-f99a876fdce7
-- title:
--   P2 M Ad3 K GA Ctv P ct Y  term 4a2fc5235650: P2 M Ad3 K GA Ctv P ct Y  term 4a2fc5235650
-- statement:
--   The P2 M Ad3 K GA Ctv P ct Y  term 4a2fc5235650 construction uses the P2 M Ad3 K GA Ctv P ct Y  term 4a2fc5235650 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L139-L160

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]

theorem P2M_Ad3_K_GA_CtvP_ctY__term_4a2fc5235650 {V : Submodule ℂ (G3K K → ℂ)} (hV : WhAK V) (hC : ContW K) {W : G3K K → ℂ} (hW : W ∈ V)
    (g : G3K K) (γ : GL (Fin 2) K) :
    ∫ y in vecDomain K (Fin 2), W (diaK (e2 K γ * sw K) * (lowM (y 0) * uni 0 0 (y 1) * g))
      ∂vecMeasure K (Fin 2) = 0 := by sorry

alias «Ad3».«K».«GA».«CtvP».«ctY'_term» := P2M_Ad3_K_GA_CtvP_ctY__term_4a2fc5235650
