-- Prove2me | solution 1 for GlobalTheory.NilLie.cen_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:15:41.566189+00:00
-- url     : https://prove2.me/submissions/f8493c95-edff-46aa-8021-695e86fd164b

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
import Theorems.hex_b5.hex_d6.Thm_GlobalTheory_NilLie_nil_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {s : K →+* K} {J : Matrix (Fin n) (Fin n) K}
  {W : Submodule K (Fin n → K)}
namespace GlobalTheory.NilLie
theorem _root_.solution {Y Y' : Matrix (Fin n) (Fin n) K} (h : InCen s J W Y) (h' : InCen s J W Y') :
    InCen s J W (Y - Y') :=
  ⟨nil_sub h.1 h'.1, fun u hu => by rw [sub_mulVec, h.2 u hu, h'.2 u hu, sub_zero]⟩
end GlobalTheory.NilLie
