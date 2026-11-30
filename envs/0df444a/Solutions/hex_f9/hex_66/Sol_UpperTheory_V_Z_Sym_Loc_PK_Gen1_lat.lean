-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.Gen1.lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:33:09.625532+00:00
-- url     : https://prove2.me/submissions/69d473b7-1c73-48c8-8857-0a65948dae4b

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_e6.hex_8b.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_int
import Theorems.hex_11.hex_9a.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_im_ne
import Theorems.hex_92.hex_e6.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
namespace Gen1
theorem _root_.solution (L : IsLoc O Δ) {x : Etau K τ} (h : Gen1 O x) : IsLat O τ (Mx O τ) := by
  classical
  refine ⟨⟨{1, x}, by rw [h.span L]; simp⟩, eq_top_iff.2 fun w _ => ?_⟩
  have h0 := h.im_ne
  rw [show w = (w.re - w.im / x.im * x.re) • (1 : Etau K τ) + (w.im / x.im) • x by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; field_simp]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span isIntegral_one)) (Submodule.smul_mem _ _ (Submodule.subset_span h.int))
end Gen1
end UpperTheory.V.Z.Sym.Loc.PK
