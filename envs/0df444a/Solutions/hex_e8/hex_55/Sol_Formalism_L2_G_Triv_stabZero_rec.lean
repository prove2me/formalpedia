-- Prove2me | solution 1 for Formalism.L2.G.Triv.stabZero_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:22:16.060278+00:00
-- url     : https://prove2.me/submissions/519e6a58-e3e7-4af7-b84f-52bb03925641

import Definitions.hex_3c.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsStab
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_ed.hex_ce.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GenCoprime
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Theorems.hex_16.hex_42.Thm_Formalism_L2_G_Triv_card_stab
import Theorems.hex_a1.hex_28.Thm_Formalism_L2_Herm_ClassTie_card_stab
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
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.Triv
theorem _root_.solution (D : D7) (lev : LevelData D) (u : D.what₂.Word) : (D.mem u).C.StabZero := fun c =>
  (Nat.card_eq_one_iff_unique.1 (card_stab (lev u) D.host.g_prime D.host.g_ne c)).1
end Formalism.L2.G.Triv
