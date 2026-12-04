-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.locL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:12.843479+00:00
-- url     : https://prove2.me/submissions/9452b417-1015-40f0-9a38-85f39e01a7c6

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1d.hex_e4.Thm_Formalism_L2_Col_rll_latS_mono
import Theorems.hex_e3.hex_51.Thm_Formalism_L2_Col_rll_locL_le_of_smul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_44.hex_d7.Thm_GlobalTheory_ZCount_mem_stdLat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {L : Submodule (𝓞 E) (Fin n → E)} {t : 𝓞 E}
    (hL : ∀ x, x ∈ L ↔ ∀ j : Fin n, ∃ r : 𝓞 E, x j = (r : E) ∧ (j.1 + 1 = n → t ∣ r)) {d : 𝓞 F} (hd : d ∉ v.asIdeal)
    (ht : t ∣ algebraMap (𝓞 F) (𝓞 E) d) : Formalism.L2.Herm.locL v L = Formalism.L2.Herm.locL v (Formalism.L2.Col.stdLat E n) := by
  refine le_antisymm (rll_latS_mono n v fun x hx => (mem_stdLat x).2 fun i => ?_) (rll_locL_le_of_smul n v hd fun l hl => ?_)
  · obtain ⟨r, hr, -⟩ := (hL x).1 hx i
    exact ⟨r, hr.symm⟩
  · choose r hr using (mem_stdLat l).1 hl
    refine (hL _).2 fun j => ⟨algebraMap (𝓞 F) (𝓞 E) d * r j, ?_, fun _ => ht.mul_right _⟩
    rw [Pi.smul_apply, Algebra.smul_def, ← hr, ← map_mul]
end GlobalTheory.Mem.Col2.TypeLev
