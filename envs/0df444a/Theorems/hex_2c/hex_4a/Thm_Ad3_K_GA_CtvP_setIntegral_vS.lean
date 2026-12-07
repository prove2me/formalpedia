-- Prove2me | Theorems.hex_2c.hex_4a.Thm_Ad3_K_GA_CtvP_setIntegral_vS
-- name    : Ad3.K.GA.CtvP.setIntegral_vS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:49.104436+00:00
-- url     : https://prove2.me/theorems/2c4adda6-f0b2-5f02-b9cd-aebb2690b48b
-- title:
--   Ctv P: set Integral v S
-- statement:
--   The Ctv P construction uses the set Integral v S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/InverseLowerLeftNeZero.lean#L27-L40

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

theorem Ad3.K.GA.CtvP.setIntegral_vS {V : Submodule ℂ (G3K K → ℂ)} (hV : WhAK V) (hC : ContW K) (hM : MajV K)
    {W : G3K K → ℂ} (hW : W ∈ V) {ι : Type} [Fintype ι] {h : (ι → 𝔸[K]) → G3K K} (hh : Continuous h)
    {χ : (ι → 𝔸[K]) → ℂ} (hχ : Continuous χ) (hχ1 : ∀ y, ‖χ y‖ = 1) (g : G3K K) :
    ∫ y in vecDomain K ι, vS W (h y * g) * χ y ∂vecMeasure K ι =
      ∑' q : NQ K, ∫ y in vecDomain K ι, W (diaK (e2 K q.out * sw K) * (h y * g)) * χ y ∂vecMeasure K ι := by sorry
