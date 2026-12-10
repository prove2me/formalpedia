-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.EmbExt.mem_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:31.182482+00:00
-- url     : https://prove2.me/submissions/329714d1-e28f-405b-b304-9812965388f0

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt
namespace GlobalTheory.LocM.Cht.EmbExt
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) (x : 𝓞 F) :
    x ∈ idl F A ↔ A.valuation (algebraMap F Ω (x : F)) < 1 := Iff.rfl
end GlobalTheory.LocM.Cht.EmbExt
