-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.den_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:30:59.440095+00:00
-- url     : https://prove2.me/submissions/f5131b8b-deef-417d-a139-2ba88ebef5d3

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_bb.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_den_fin
import Theorems.hex_15.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_incl_den
import Theorems.hex_d4.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_coe_mul_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution {ι : Type*} [Finite ι] (e : ι → E) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d : F) • e i) := by
  obtain ⟨d, hd, h⟩ := den_fin (F := F) (E := E) fun i => (1 : Af F) ⊗ₜ[F] e i
  obtain ⟨D, hD, h'⟩ := incl_den (F := F) (E := E)
  refine ⟨D * d, mul_ne_zero hD hd, fun i => ?_⟩
  have := h' ((d : F) • e i) (by rw [TensorProduct.tmul_smul]; exact h i)
  rwa [coe_mul_smul]
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
