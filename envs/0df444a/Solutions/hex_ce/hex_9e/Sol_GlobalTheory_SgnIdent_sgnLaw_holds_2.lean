-- Prove2me | solution 2 for GlobalTheory.SgnIdent.sgnLaw_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:28:01.397963+00:00
-- url     : https://prove2.me/submissions/5e261382-d114-4917-a2c0-eaaf378b04dd

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Theorems.hex_5a.hex_e3.Thm_GlobalTheory_SgnIdent_mem_GQ_sgn
import Theorems.hex_10.hex_0a.Thm_GlobalTheory_SgnIdent_mem_GfC_sgn
import Theorems.hex_cf.hex_8b.Thm_GlobalTheory_SgnIdent_mem_GinfC_sgn
import Theorems.hex_77.hex_47.Thm_GlobalTheory_SgnIdent_uh_sgn
import Theorems.hex_2c.hex_4a.Thm_GlobalTheory_SgnIdent_lieAt_sgn
import Theorems.hex_fb.hex_a3.Thm_GlobalTheory_SgnIdent_atTau_sgn
import Theorems.hex_d7.hex_3e.Thm_GlobalTheory_SgnIdent_meas_sgn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnIdent
variable {D : D7}
namespace GlobalTheory.SgnIdent
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (ε : Bool) (V : HSp D), SgnLaw θ ε V :=
  fun _ θ hθ ε V => ⟨mem_GQ_sgn ε V, mem_GfC_sgn ε V, mem_GinfC_sgn ε V, uh_sgn ε V, lieAt_sgn ε V,
    fun τ g => atTau_sgn θ hθ ε V τ g, fun ν 𝓕 hν h𝓕 => meas_sgn ε V ν 𝓕 hν h𝓕⟩
end GlobalTheory.SgnIdent
