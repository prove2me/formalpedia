-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.colProG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:11:07.017818+00:00
-- url     : https://prove2.me/submissions/c0f2577e-1ac3-47ec-8a2a-e814976aad07

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_ec.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_iwProG
import Theorems.hex_75.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_proGTransfer_of_cont
import Theorems.hex_bf.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ProGW_split_cont_of_homeo
import Theorems.hex_a9.hex_4d.Thm_Formalism_BasicNotions_Spaces_baseGram_isHermitian
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_a0.hex_6c.Thm_Formalism_L2_G_isUnit_det_gram0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution (hE : LocalEndHomeo) {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    (L : ColLevel R F E sp gp C A clsLat) (hp : ∀ i, (gp i).Prime) : L.ProG := fun i v h => by
  obtain ⟨hsc, hsic⟩ := split_cont_of_homeo hE F E sp.cm.sig v (L.splitG i v h) (L.splitG_sig i v h)
  exact proGTransfer_of_cont F E R.k sp.cm.sig sp.gram0 sp.baseGram_isHermitian (Formalism.L2.G.isUnit_det_gram0 sp) v
    (L.splitG i v h) (L.splitG_sig i v h) hsc hsic (L.frG i v h) (iwU F R.k v) (L.Uloc v) (L.Uloc_le v)
    (L.Uloc_g i v h) (gp i) (iwProG F R.k v (gp i) (hp i) h)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
