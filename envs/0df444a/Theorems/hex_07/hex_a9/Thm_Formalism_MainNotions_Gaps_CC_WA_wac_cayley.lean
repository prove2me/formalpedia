-- Prove2me | Theorems.hex_07.hex_a9.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_cayley
-- name    : Formalism.MainNotions.Gaps.CC.WA.wac_cayley
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:22.866174+00:00
-- url     : https://prove2.me/theorems/07a93aff-73b2-5cdb-83cd-6ebac6c46954
-- title:
--   WA: wac cayley
-- statement:
--   The WA construction uses the wac cayley property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L167-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L167-L338

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {E A O : Type} [Field E] [CommRing A] [CommRing O] [IsDomain O]
  {n : Type} [Fintype n] [DecidableEq n]
variable {ι : E →+* A} {σ : E →+* E} {τ : A →+* A} {S : Subring A} {d : O →+* E}

theorem Formalism.MainNotions.Gaps.CC.WA.wac_cayley (H : WacCtx ι σ τ S d) (J : Matrix n n E) (hJ : cT σ J = J)
    (hJd : IsUnit J.det) (G : Matrix n n A) (hG : cT τ G * J.map ι * G = J.map ι)
    (hP : IsUnit (1 + G).det) (r : O) (hr : r ≠ 0) :
    ∃ Γ : Matrix n n E, cT σ Γ * J * Γ = J ∧ WacSm S (ι (d r)) (G - Γ.map ι) := by sorry
