-- Prove2me | solution 1 for Ad3.K.GA.ctV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:54:09.168476+00:00
-- url     : https://prove2.me/submissions/f82d5e7f-6050-4b66-9bfe-5cbd0df64b0f

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
import Theorems.hex_87.hex_63.Thm_P2M_Ad3_K_GA_CtvP_ctV_of__ba0bcbb2e96a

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
open Ad3 Ad3.K Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
namespace Ad3.K.GA
theorem _root_.solution (h1 : MajV K) (h2 : ContW K) : CtV K := CtvP.ctV_of' h1 h2
end Ad3.K.GA
