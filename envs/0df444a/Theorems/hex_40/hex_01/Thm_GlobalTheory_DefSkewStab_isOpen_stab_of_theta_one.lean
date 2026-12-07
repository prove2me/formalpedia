-- Prove2me | Theorems.hex_40.hex_01.Thm_GlobalTheory_DefSkewStab_isOpen_stab_of_theta_one
-- name    : GlobalTheory.DefSkewStab.isOpen_stab_of_theta_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:23.096231+00:00
-- url     : https://prove2.me/theorems/4001ae21-dd53-59b3-ada2-00df6341aa85
-- title:
--   Def Skew Stab: is Open stab of theta one
-- statement:
--   The Def Skew Stab construction uses the is Open stab of theta one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEmbeddingSkewHermitian.lean#L20-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEmbeddingSkewHermitian.lean#L20-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_a4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupersetStab
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory GlobalTheory.DefSkewStab
open GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DefSkewStab.isOpen_stab_of_theta_one {B : Base F E} {n : ℕ} {X : Spc F E n} (hlat : X.L.IsLattice E)
    (hθ : ∀ w, X.θ w = 1) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) : IsOpen (K : Set (UA σ X.J)) := by sorry
