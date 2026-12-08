-- Prove2me | Theorems.hex_3f.hex_a0.Thm_GlobalTheory_EisReduce_line_iff
-- name    : GlobalTheory.EisReduce.line_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:19:47.242649+00:00
-- url     : https://prove2.me/theorems/3fa0d7e8-a2b9-5be3-b03b-76544ffc7c18
-- title:
--   Eis Reduce: line iff
-- statement:
--   The Eis Reduce construction uses the line iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisAtMinusRhoOfCore.lean#L21-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisAtMinusRhoOfCore.lean#L21-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_f2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisReduce
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EisReduce.line_iff {σ : E →ₐ[F] E} {n : ℕ} {J J' : Matrix (Fin n) (Fin n) E} (e : UA σ J ≃* GAd σ J')
    (he : ∀ g, matHom _ σ J' (e g) = (g : GL (Fin n) (AF F ⊗[F] E))) (x : Fin n → E) (p : UA σ J) (l : (AF F ⊗[F] E)ˣ) :
    mat p *ᵥ incV F x = l.1 • incV F x ↔
      (matHom _ σ J' (e p)).1 * adMat F (Matrix.of fun i (_ : Fin 1) => x i) =
        l.1 • adMat F (Matrix.of fun i (_ : Fin 1) => x i) := by sorry
