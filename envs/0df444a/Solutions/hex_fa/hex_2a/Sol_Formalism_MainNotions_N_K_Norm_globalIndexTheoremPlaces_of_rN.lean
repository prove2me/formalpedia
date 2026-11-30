-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.globalIndexTheoremPlaces_of_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:07:59.908059+00:00
-- url     : https://prove2.me/submissions/7a2a8ace-ce0f-44bd-bccc-a7a6a1bec9c0

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_fa.hex_cf.Thm_Formalism_MainNotions_N_K_Norm_trivial_bound_normalized
import Theorems.hex_91.hex_bd.Thm_Formalism_MainNotions_N_K_Norm_row_normalized
import Theorems.hex_3d.hex_b6.Thm_Formalism_MainNotions_N_K_Norm_lift_normalized
import Theorems.hex_d6.hex_b4.Thm_Formalism_MainNotions_N_K_Norm_admitted_items_normalized

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (dc : TruncatedSeriesCountingIdentities.Decl D i) (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ)
    (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (cB : ℕ) (hRho : RhoCont i ρ π)
    (H : AdmR i (rN i r ρ π) ρ π → LargeLevelLemmas.GlobalIndexTheoremPlaces i (rN i r ρ π) ρ π dc lenRow e' cB)
    (hA : AdmR i r ρ π) : LargeLevelLemmas.GlobalIndexTheoremPlaces i r ρ π dc lenRow e' cB := by
  have dcm : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π := hA.2.2.2.2.2.2.2.2.2.2.2.1
  intro hR hL hT
  exact H (admitted_items_normalized i r ρ π hRho hA)
    (row_normalized i r ρ π dcm dc lenRow hR) (lift_normalized i r ρ π dcm dc e' hL) (trivial_bound_normalized i r ρ π dcm cB hT)
end Formalism.MainNotions.N.K.Norm
