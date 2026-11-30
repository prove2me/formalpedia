-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.lenAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:09:09.959042+00:00
-- url     : https://prove2.me/submissions/966d1564-b242-4180-88ce-c57ead441a16

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (τ : D.what₂.Tau) (i : Fin V.rank) :
    (lenAt V τ i : ℂ) = tauE D τ (V.hT ((orth_basis V).choose i) ((orth_basis V).choose i)) := by
  have h : starRingEnd ℂ (tauE D τ (V.hT ((orth_basis V).choose i) ((orth_basis V).choose i))) =
      tauE D τ (V.hT ((orth_basis V).choose i) ((orth_basis V).choose i)) := by
    rw [← emb_star]
    exact congrArg (tauE D τ) (V.herm.eq _ _)
  exact Complex.conj_eq_iff_re.1 h
end Formalism.L2.Fam.ThC
