-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.Gen1.int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:26:51.869694+00:00
-- url     : https://prove2.me/submissions/f6e503b0-fc2e-48bc-9ee2-c11a7fd71771

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_9a.hex_00.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_of_trace_norm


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
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace UpperTheory.V.Z.Sym.Loc.PK
namespace Gen1
theorem _root_.solution {x : Etau K τ} (h : Gen1 O x) : IsIntegral O x := by
  obtain ⟨t, ht⟩ := h.tr
  obtain ⟨n, hn⟩ := h.nm
  exact isIntegral_of_trace_norm t n ht.symm hn.symm
end Gen1
end UpperTheory.V.Z.Sym.Loc.PK
