-- Prove2me | solution 1 for GlobalTheory.Published.KFiniteVectorsUnitary.smoothVec_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:02:55.414423+00:00
-- url     : https://prove2.me/submissions/9770add2-be0d-42b8-9ba2-51262b7845f2

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Theorems.hex_e5.hex_55.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_analytic
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothVec
import Theorems.hex_48.hex_c1.Thm_GlobalTheory_Published_HarishChandraModules_analytic
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_Published_HarishChandraModules_smoothVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.REAL (Jm Kset inG)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsKTypeOf IsDS lowKSub UJset)
open Formalism.L2.Theta (SmoothVec dRep)
open GlobalTheory GlobalTheory.Published
open GlobalTheory.KFinVec
open GlobalTheory.Published.KFiniteVectorsUnitary
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.Published.KFiniteVectorsUnitary
theorem _root_.solution [CompleteSpace H] (h : KFiniteVectorsUnitary) (hU : IsURepOn (UJset ε) σ)
    (hI : IsIrredOn (UJset ε) σ) {v : H} (hv : IsKFin ε σ v)
    {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (hG : Pᴴ * Jm ε * P = G) :
    SmoothVec {X | Xᴴ * G + G * X = 0} (fun g => σ (P * g * P⁻¹)) v :=
  (h.analytic hU hI hv).smoothVec hP hG
end GlobalTheory.Published.KFiniteVectorsUnitary
