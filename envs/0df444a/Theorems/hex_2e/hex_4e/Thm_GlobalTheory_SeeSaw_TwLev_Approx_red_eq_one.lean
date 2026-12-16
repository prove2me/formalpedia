-- Prove2me | Theorems.hex_2e.hex_4e.Thm_GlobalTheory_SeeSaw_TwLev_Approx_red_eq_one
-- name    : GlobalTheory.SeeSaw.TwLev.Approx.red_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:35:35.02656+00:00
-- url     : https://prove2.me/theorems/2e4e164c-093e-57a1-9bcb-6ea754b88be2
-- title:
--   Approx: red eq one
-- statement:
--   The Approx construction uses the red eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelReadingRationalAtTwistExtendsIntegralUnitar.lean#L27-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelReadingRationalAtTwistExtendsIntegralUnitar.lean#L27-L71

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongruenceOneMatricesMemNhdsOneStatement
import Definitions.hex_19.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalAtPrimesUnitaryCongruentOneStatement
import Definitions.hex_b5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReadingRationalAtTwistExtendsIntegralUnitar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev GlobalTheory.SeeSaw.TwLev.Approx

theorem GlobalTheory.SeeSaw.TwLev.Approx.red_eq_one {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : CMData F E) {n : ℕ} [NeZero n] (a : 𝓞 E) (ha : a ≠ 0) {u : GL (Fin n) (AfE F E)} (hu : u ∈ UAd hc n)
    (h : GlobalTheory.Mem.ColAd.CongOne a u) :
    ∃ hS : u ∈ St (1 : GL (Fin n) (AfE F E)), ∀ w : HeightOneSpectrum (𝓞 E), a ∈ w.asIdeal →
      redAt (1 : GL (Fin n) (AfE F E)) w ⟨u, hS⟩ = 1 := by sorry
