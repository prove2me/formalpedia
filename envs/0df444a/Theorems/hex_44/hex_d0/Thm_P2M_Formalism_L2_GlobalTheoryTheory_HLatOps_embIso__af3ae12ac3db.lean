-- Prove2me | Theorems.hex_44.hex_d0.Thm_P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:40:35.389768+00:00
-- url     : https://prove2.me/theorems/44d0640e-44c7-5001-b45c-89e6d1629c43
-- title:
--   P2 M Formalism L2 Global Theory Theory HLat Ops emb Iso  af3ae12ac3db: P2 M Formalism L2 Global Theory Theory HLat Ops emb Iso  af3ae12ac3db
-- statement:
--   The P2 M Formalism L2 Global Theory Theory HLat Ops emb Iso  af3ae12ac3db construction uses the P2 M Formalism L2 Global Theory Theory HLat Ops emb Iso  af3ae12ac3db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L543-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/HLatOpsP.lean#L543-L565

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db (A B : HLat K) (ψ : A.V →ₗ[K] B.V) (U : Submodule K B.V) (hB : FrameOK B)
    (hψ : Function.Injective ψ) (hU : LinearMap.range ψ = U)
    (hn : ∀ v x, normAt A.b A.X v x = normAt B.b B.X v (ψ x))
    (hL : A.L = B.L.comap (ψ.restrictScalars (𝓞 K))) :
    ∃ I : Iso A (sub B U), ∀ x : A.V, U.subtype (I.e x) = ψ x := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«HLatOps».«embIso'» := P2M_Formalism_L2_GlobalTheoryTheory_HLatOps_embIso__af3ae12ac3db
