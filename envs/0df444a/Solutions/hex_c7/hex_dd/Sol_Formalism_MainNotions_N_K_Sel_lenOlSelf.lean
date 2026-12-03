-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Sel.lenOlSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:23.251299+00:00
-- url     : https://prove2.me/submissions/e6bf38eb-fad0-4115-826f-1af91185dbf5

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
import Theorems.hex_90.hex_7b.Thm_Formalism_MainNotions_N_K_Sel_length_semilinear
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.K.Sel
theorem _root_.solution {D : D7} (i : D.nd.Loc) : LenOlSelf i := by
  intro w hw
  unfold lenOl eON
  rw [Br.PD_p]
  have h1 := RingHomInvPair.of_ringEquiv (D.nbr i w hw).eO
  have h2 := RingHomInvPair.symm ((D.nbr i w hw).eO : D.nd.O i →+* ↥(OL (D.nbr i w hw).LL))
    ((D.nbr i w hw).eO.symm : ↥(OL (D.nbr i w hw).LL) →+* D.nd.O i)
  have h := length_semilinear (D.nbr i w hw).eO (quotSL (D.nbr i w hw).eO ((D.nd.l i : ℕ) : D.nd.O i))
  rw [map_natCast] at h
  exact h.symm
end Formalism.MainNotions.N.K.Sel
