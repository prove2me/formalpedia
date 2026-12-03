-- Prove2me | solution 1 for Formalism.L2.Col.LevOff.notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:02:22.484967+00:00
-- url     : https://prove2.me/submissions/53d8d03a-8fcd-4dd4-8f1a-b7440065f9e6

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_SplitOff_ne_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
namespace LevOff
theorem _root_.solution {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S0 : Set (HeightOneSpectrum (𝓞 E))}
    (P : LevOff ST SG S0) : (P.1 ∉ ST ∧ conjPrime₂ P.1 ∉ ST) ∧ (P.1 ∉ SG ∧ conjPrime₂ P.1 ∉ SG) ∧ (P.1 ∉ S0 ∧ conjPrime₂ P.1 ∉ S0) :=
  ⟨⟨fun h => (SplitOff.ne_of_mem P (Or.inl (Or.inr h))).1 rfl, fun h => (SplitOff.ne_of_mem P (Or.inl (Or.inr h))).2 rfl⟩,
    ⟨fun h => (SplitOff.ne_of_mem P (Or.inr h)).1 rfl, fun h => (SplitOff.ne_of_mem P (Or.inr h)).2 rfl⟩,
    ⟨fun h => (SplitOff.ne_of_mem P (Or.inl (Or.inl h))).1 rfl, fun h => (SplitOff.ne_of_mem P (Or.inl (Or.inl h))).2 rfl⟩⟩
end LevOff
end Formalism.L2.Col
