-- Prove2me | solution 1 for GlobalTheory.LocM.RootsPrescribe.exists_smul_of_mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:18:17.44643+00:00
-- url     : https://prove2.me/submissions/3227839b-e36a-425b-b874-d8c0e8990a28

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHolds
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.RootsPrescribe
namespace GlobalTheory.LocM.RootsPrescribe
theorem _root_.solution {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {I J : Ideal R} {r : R}
    (hc : I ⊔ J = ⊤) (hp : I * J = Ideal.span {r}) {x : L} (hI : x ∈ I • (⊤ : Submodule R L))
    (hJ : x ∈ J • (⊤ : Submodule R L)) : ∃ b, x = r • b := by
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (show (1 : R) ∈ I ⊔ J from hc ▸ Submodule.mem_top)
  have h1 : u • x ∈ (I * J) • (⊤ : Submodule R L) := by
    rw [mul_smul]; exact Submodule.smul_mem_smul hu hJ
  have h2 : v • x ∈ (I * J) • (⊤ : Submodule R L) := by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem_smul hv hI
  have h3 : x ∈ (I * J) • (⊤ : Submodule R L) := by
    have := Submodule.add_mem _ h1 h2
    rwa [← add_smul, huv, one_smul] at this
  rw [hp, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h3
  obtain ⟨b, -, hb⟩ := h3
  exact ⟨b, hb.symm⟩
end GlobalTheory.LocM.RootsPrescribe
