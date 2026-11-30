-- Prove2me | Theorems.hex_2e.hex_49.Thm_PositivityTheory_RgUd_TP_Desc_Restr_Ppull2B_comp_mem
-- name    : PositivityTheory.RgUd.TP.Desc.Restr.Ppull2B.comp_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:56:04.150772+00:00
-- url     : https://prove2.me/theorems/2e494b2c-19e8-50dc-afe2-e41bea4d3585
-- title:
--   Ppull2 B: comp mem
-- statement:
--   The Ppull2 B construction uses the comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/FibVanPull.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/FibVanPull.lean#L26-L30

import Definitions.hex_0e.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PullPieces
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_8e.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FibVanPull
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker Set Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.Ppull2B
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n N q : ℕ} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {Z' : Subalgebra k (Matrix (Fin N) (Fin N) k)}
  {φ : Matrix (Fin n) (Fin n) k →+* Matrix (Fin N) (Fin N) k} {e : (Fin n → k) ≃+ (Fin N → k)}

theorem PositivityTheory.RgUd.TP.Desc.Restr.Ppull2B.comp_mem (hd : PhiData q Z Z' φ e) {f : Sp k N → ℂ} (hf : f ∈ locallyConstantCompactSupport (Sp k N) ℂ ℂ) :
    f ∘ Φ φ e ∈ locallyConstantCompactSupport (Sp k n) ℂ ℂ := by sorry
