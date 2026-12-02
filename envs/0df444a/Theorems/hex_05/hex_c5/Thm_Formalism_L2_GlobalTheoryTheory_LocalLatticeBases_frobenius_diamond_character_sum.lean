-- Prove2me | Theorems.hex_05.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_diamond_character_sum
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_diamond_character_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:09:37.510153+00:00
-- url     : https://prove2.me/theorems/05c51670-127f-5714-8b12-28ac03292782
-- title:
--   Local Lattice Bases: frobenius diamond character sum
-- statement:
--   The Local Lattice Bases construction uses the frobenius diamond character sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L162-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L162-L175

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_diamond_character_sum (i : ℕ) (v : (D.mem u).A.vT) (φ : Formalism.MainNotions.product_first_zeroth_parts.Fn D u i) (c : (D.mem u).C.cls i) :
    Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v (Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v φ) c = ∑ g ∈ Finset.univ.filter
      (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c) => g ((D.fm u).te i v c) = 1),
      ∑ a : ((D.mem u).A.Fv v)ˣ, (D.mem u).A.psiT v (a : (D.mem u).A.Fv v) •
        (D.fm u).dnT i v c g (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a φ ((D.fm u).dn i v c g)) := by sorry
