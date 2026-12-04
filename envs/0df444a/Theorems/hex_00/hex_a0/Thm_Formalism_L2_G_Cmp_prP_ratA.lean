-- Prove2me | Theorems.hex_00.hex_a0.Thm_Formalism_L2_G_Cmp_prP_ratA
-- name    : Formalism.L2.G.Cmp.prP_ratA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:13:46.96123+00:00
-- url     : https://prove2.me/theorems/00a08ae6-5322-50ed-919a-c7e0dcb13354
-- title:
--   Cmp: pr P rat A
-- statement:
--   The Cmp construction uses the pr P rat A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsOrb.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsOrb.lean#L56-L61

import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_0c.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PtGComp
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]

theorem Formalism.L2.G.Cmp.prP_ratA (I : LocId L p nV W Qq) {m : ℕ} (hk : m + 1 = R.k) (γ : UJ (sp.cm.sig : E →+* E) sp.gram0) (v : Fin nV) :
    prP I hk (ratA sp γ) v = (castGL hk Qq).symm ((I.frQ v)⁻¹ * bc (I.iw v) (γ : GL (Fin R.k) E) * I.frQ v) := by sorry
