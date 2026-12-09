-- Prove2me | Theorems.hex_2f.hex_b7.Thm_GlobalTheory_EisMaxCompare_iwasawa
-- name    : GlobalTheory.EisMaxCompare.iwasawa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:06:44.66614+00:00
-- url     : https://prove2.me/theorems/2fb76e19-ab53-55dc-a60b-dd0ce273fbbf
-- title:
--   Eis Max Compare: iwasawa
-- statement:
--   The Eis Max Compare construction uses the iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L172-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L172-L200

import Mathlib
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedean
import Definitions.hex_2d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelic
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlace
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_AdelicIwasawa_iwasawa
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_RealIwasawa_iwasawa
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_ValIwasawa_iwasawa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Doubling Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField GlobalTheory.EisLine GlobalTheory.Eis
  IsDedekindDomain TensorProduct
open Formalism.UG (cT UJ bc IsInertAt)
open GlobalTheory GlobalTheory.EisMaxCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EisMaxCompare.iwasawa {σ : E →ₐ[F] E} (hc : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {n j : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {C C' : Matrix (Fin n) (Fin j) E}
    (hCC : cT (σ : E →+* E) C * J * C = 0) (hCC' : cT (σ : E →+* E) C * J * C' = 1)
    (hC'C : cT (σ : E →+* E) C' * J * C = 1) (hC'C' : cT (σ : E →+* E) C' * J * C' = 0)
    {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L] (hL : ∀ v, IsSelfDualAt σ J L v)
    {a : GL (Fin n) (AF F ⊗[F] E)} (ha : IsMajorantFrame σ J a) (g : GAd σ J) :
    ∃ p ∈ parFlag σ J C (fun _ => 0), ∃ k ∈ levelAll σ J L a, g = p * k := by sorry
