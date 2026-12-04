-- Prove2me | Theorems.hex_0d.hex_d9.Thm_Formalism_L2_G_Triv_U_stab
-- name    : Formalism.L2.G.Triv.U_stab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:54.633936+00:00
-- url     : https://prove2.me/theorems/0dd9b043-0265-555e-8b81-d84ee2ac5380
-- title:
--   Triv: U stab
-- statement:
--   The Triv construction uses the U stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GramTotallyDefinite.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TrivialTransfer/GramTotallyDefinite.lean#L54-L57

import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_ed.hex_ce.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GenCoprime
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}

theorem Formalism.L2.G.Triv.U_stab (L : ColLevel R F E sp gp C A clsLat) (x : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (hx : x ∈ L.U)
    (v : HeightOneSpectrum (𝓞 F)) :
    bc (prV (E := E) v) x ∈ stabGL (latS (F := F) (v.adicCompletion F) (SV E v) L.Lb) := by sorry
