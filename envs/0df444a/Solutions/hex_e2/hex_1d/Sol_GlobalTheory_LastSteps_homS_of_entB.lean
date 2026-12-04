-- Prove2me | solution 1 for GlobalTheory.LastSteps.homS_of_entB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:19:00.0249+00:00
-- url     : https://prove2.me/submissions/909dace3-3008-43fb-861c-c258c88c00b3

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_LastSteps_mem_homS_sclLat
import Theorems.hex_09.hex_58.Thm_GlobalTheory_LastSteps_eN_eq
import Theorems.hex_42.hex_be.Thm_GlobalTheory_LastSteps_fIdx_fPos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.LastSteps
theorem _root_.solution {n' c' n c k₀ : ℕ} (hk' : k₀ ≤ n') (hk : k₀ ≤ n) {ex' ex : ℕ → ℕ} {x : HomE E (n' + c') (n + c)}
    (h : ∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB (qOf P) k₀ c' n' c n ex' ex x p p')) :
    x ∈ homS (LocE.lamY P (qOf P) n' c' ex') (LocE.lamY P (qOf P) n c ex) := by
  refine mem_homS_sclLat.2 fun l l' => ?_
  obtain ⟨h1, h2⟩ := fIdx_fPos hk l.2
  obtain ⟨h1', h2'⟩ := fIdx_fPos hk' l'.2
  have := h _ _ h1 h1'
  unfold LocE.entB Loc.atN at this
  rw [h2, h2', dif_pos l.2, eN_eq l'.2] at this
  exact this
end GlobalTheory.LastSteps
