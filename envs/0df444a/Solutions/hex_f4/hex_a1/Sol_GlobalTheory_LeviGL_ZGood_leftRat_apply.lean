-- Prove2me | solution 1 for GlobalTheory.LeviGL.ZGood.leftRat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:55:35.994985+00:00
-- url     : https://prove2.me/submissions/5d1f0124-14fa-430c-8d61-07814fab38c7

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_8a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPerpEmb
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTypes
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRep
import Definitions.hex_33.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEvalEqTop
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviGL GlobalTheory.LeviGL.ZGood
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.LeviGL.ZGood
theorem _root_.solution (γ : GL (Fin a) E) (φ : Sm E a) (g : GA E a) :
    (leftRat γ φ).1 g = φ.1 (ratGL E a γ * g) := rfl
end GlobalTheory.LeviGL.ZGood
