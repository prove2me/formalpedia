-- Prove2me | Theorems.hex_0a.hex_7c.Thm_PositivityTheory_RgJS_RigidityLemmas_exists_fin
-- name    : PositivityTheory.RgJS.RigidityLemmas.exists_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:35:18.022105+00:00
-- url     : https://prove2.me/theorems/0a7ced84-6619-5794-b55c-9c3f72b2529f
-- title:
--   Rigidity Lemmas: exists fin
-- statement:
--   The Rigidity Lemmas construction uses the exists fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/RigidityCriterion/JacquetShalikaRigidityOfBound.lean#L21-L27

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_cf.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_RigidityCriterion_JacquetShalikaRigidityOfBound
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RigidityLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.RigidityLemmas.exists_fin {d : ℕ} (B : Multiset ℂˣ) (hB : Multiset.card B = d) :
    ∃ f : Fin d → ℂˣ, Finset.univ.val.map f = B := by sorry
