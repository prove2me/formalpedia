-- Prove2me | Theorems.hex_0b.hex_e8.Thm_UpperTheory_bigZeta_stdSchwartz_translate_eq_smallZeta
-- name    : UpperTheory.bigZeta_stdSchwartz_translate_eq_smallZeta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:47.749151+00:00
-- url     : https://prove2.me/theorems/0be84c5c-9d61-544d-b920-913ea8932308
-- title:
--   Upper Theory: big Zeta std Schwartz translate eq small Zeta
-- statement:
--   The Upper Theory construction uses the big Zeta std Schwartz translate eq small Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/BigPStdSchwartzTranslateEqSmallPOfIsUnif.lean#L181-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/BigPStdSchwartzTranslateEqSmallPOfIsUnif.lean#L181-L191

import Mathlib
import Definitions.hex_43.hex_44.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FinMatchDefs
import Definitions.hex_f8.hex_b4.Def_Development_AutomorphicArithmetic_DivisorFrames_ShellSumEqConstOfTwistEqIndicatorDoubleCoset
import Definitions.hex_1a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFrameBlocksDetAndNegTranspose
import Definitions.hex_df.hex_be.Def_Development_AutomorphicArithmetic_DivisorFrames_BigPStdSchwartzTranslateEqSmallPOfIsUnif
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.Grid GlobalTheory.ChainFr GlobalTheory.SquareComm GlobalTheory.FinMatch
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model piW chrW unifAt latAtV At SInf)
open GlobalTheory.TripleRead (thO ptO)
open GlobalTheory.AdelicU (evFin splitPrime)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.bigZeta_stdSchwartz_translate_eq_smallZeta :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ϖ : kˣ), GlobalTheory.SplitFlip.IsUnif ϖ →
        ∀ (α β ν : kˣ →* ℂˣ), ν = α / β → ∀ (c a a' : ℕ) (g : GL (Fin a) k) (g' : GL (Fin a') k) (κ : GL (Fin (a + a')) k),
        GlobalTheory.SplitFlip.bigP (GlobalTheory.SplitFlip.haarVol (GlobalTheory.SplitWeil.KO k (Fin a))) ϖ finSumFinEquiv ν β
                     (fun Y : Matrix (Fin a) (Fin (a + a')) k => GlobalTheory.StdPairCone.stdA ν ϖ c a a' (g.1 * Y * κ.1ᵀ)) ≠ 0 ∧
        ∃ l : ℂ, GlobalTheory.SplitFlip.bigP (GlobalTheory.SplitFlip.haarVol (GlobalTheory.SplitWeil.KO k (Fin a))) ϖ finSumFinEquiv ν β
            (fun Y : Matrix (Fin a) (Fin (a + a')) k => GlobalTheory.StdPairCone.stdA ν ϖ c a a' (g.1 * Y * κ.1ᵀ)) =
          GlobalTheory.SplitFlip.smallP (GlobalTheory.SplitFlip.haarVol (GlobalTheory.SplitWeil.KO k (Fin a'))) finSumFinEquiv ν α
            (l • fun Y : Matrix (Fin a') (Fin (a + a')) k => GlobalTheory.StdPairCone.stdB ν ϖ c a a' (g'.1 * Y * (κ⁻¹).1)) := by sorry
