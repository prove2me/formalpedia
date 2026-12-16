-- Prove2me | solution 1 for GlobalTheory.OpenPrinc.incl_mem_intV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:51:14.256743+00:00
-- url     : https://prove2.me/submissions/bfa586c6-26d0-4e9c-abe1-09ef0046428f

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegralAlt
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OpenPrinc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.OpenPrinc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {e : E} (he : IsIntegral ℤ e) :
    inclE (v.adicCompletion F) e ∈ intV E v :=
  Subring.subset_closure (Or.inl ⟨⟨e, ⟨⟨e, he⟩, rfl⟩⟩, rfl⟩)
end GlobalTheory.OpenPrinc
