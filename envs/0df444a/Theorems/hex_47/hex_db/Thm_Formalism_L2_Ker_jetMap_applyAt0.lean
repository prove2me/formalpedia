-- Prove2me | Theorems.hex_47.hex_db.Thm_Formalism_L2_Ker_jetMap_applyAt0
-- name    : Formalism.L2.Ker.jetMap_applyAt0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:48:52.148147+00:00
-- url     : https://prove2.me/theorems/47db84e1-d810-5e39-81c5-bbfb6a891055
-- title:
--   Ker: jet Map apply At0
-- statement:
--   The Ker construction uses the jet Map apply At0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L723-L731
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L723-L731

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.MainNotions

theorem Formalism.L2.Ker.jetMap_applyAt0 (D : D7) {N N' : ℕ} (s : D.what₂.Tau → ℂ) (G : TaylorLogMetric.VC D N N' → ℂ) (Q : MvPolynomial (GL3Theta.FrV D N) ℂ)
    (y' : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ) :
    eval (fun k : D.what₂.Tau × Fin N' × Fin N' => y' k.1 k.2.1 k.2.2) (jetMap (ι := D.what₂.Tau) (jetC s G) (fun _ => 0) Q) =
      GL3Theta.applyAt0 D (GL3Theta.polD D s Q y') G := by sorry
