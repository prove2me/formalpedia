-- Prove2me | Theorems.hex_38.hex_60.Thm_PositivityTheory_RgUd_Prod_LF_emb_scalar_mem_levi
-- name    : PositivityTheory.RgUd.Prod.LF.emb_scalar_mem_levi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:37:28.213343+00:00
-- url     : https://prove2.me/theorems/3860810d-3bad-5f9a-94cd-9554bcbc9000
-- title:
--   LF: emb scalar mem levi
-- statement:
--   The LF construction uses the emb scalar mem levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/LeviScalars/EmbScalarMemLevi.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/LeviScalars/EmbScalarMemLevi.lean#L105-L112

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_bb.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_LeviScalars_EmbScalarMemLevi
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.LF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Prod.LF.emb_scalar_mem_levi {n t N : ℕ} (h : n + t = N) (x : kˣ) :
    emb₂ k (stdSum h) (GeneralLinearGroup.scalar (Fin n) x, 1) ∈ GroundTheory.Automorphic.Parabolic.levi k N (bb n N) := by sorry
