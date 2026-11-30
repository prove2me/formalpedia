-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admitted_items_normalized
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:58:33.476907+00:00
-- url     : https://prove2.me/submissions/d3476ac1-f2fd-4fa4-9cd2-bb4256ee4664

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_b7.hex_00.Thm_Formalism_MainNotions_N_K_Norm_admG1_rN
import Theorems.hex_70.hex_e1.Thm_Formalism_MainNotions_N_K_Norm_admG3_rN_of_absIrrDistinct
import Theorems.hex_12.hex_10.Thm_Formalism_MainNotions_N_K_Norm_admG4_rN
import Theorems.hex_e2.hex_6a.Thm_Formalism_MainNotions_N_K_Norm_admG6_rN
import Theorems.hex_3b.hex_29.Thm_Formalism_MainNotions_N_K_Norm_semisimple_normalized
import Theorems.hex_6e.hex_5e.Thm_Formalism_MainNotions_N_K_Norm_decomposes_normalized
import Theorems.hex_cb.hex_c4.Thm_Formalism_MainNotions_N_K_Norm_continuity_normalized
import Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_N_K_Norm_admG2_rN
import Theorems.hex_af.hex_18.Thm_Formalism_MainNotions_N_K_Norm_admG5_rN
import Theorems.hex_e4.hex_74.Thm_Formalism_MainNotions_N_K_Norm_abs_irreducible_normalized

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
theorem _root_.solution (hRho : RhoCont i ρ π) (hA : AdmR i r ρ π) : AdmR i (rN i r ρ π) ρ π := by
  obtain ⟨g1, g2, g3, g4, g5, g5x, g6, bk, bka, ct, ss, dcm, ep, tie, sh, fo, h2, fin, cft⟩ := hA
  exact ⟨admG1_rN i r ρ π dcm g1, admG2_rN i r ρ π dcm g2, admG3_rN_of_absIrrDistinct i r ρ π dcm g3 (abs_irreducible_normalized i r ρ π dcm g3.1),
    admG4_rN i r ρ π dcm g4, admG5_rN i r ρ π dcm g5, g5x, admG6_rN i r ρ π dcm g6, bk, bka,
    continuity_normalized i r ρ π hRho ct, semisimple_normalized i r ρ π dcm ss, decomposes_normalized i r ρ π, ep, tie, sh, fo, h2, fin, cft⟩
end Formalism.MainNotions.N.K.Norm
