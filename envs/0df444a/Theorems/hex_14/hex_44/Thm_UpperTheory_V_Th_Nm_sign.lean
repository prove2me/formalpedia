-- Prove2me | Theorems.hex_14.hex_44.Thm_UpperTheory_V_Th_Nm_sign
-- name    : UpperTheory.V.Th.Nm.sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T12:49:16.421569+00:00
-- url     : https://prove2.me/theorems/14440cda-688f-581f-879e-6e0216274708
-- title:
--   Nm: sign
-- statement:
--   The Nm construction uses the sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/SgConjConj.lean#L60-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NormsAndPolarizations/SgConjConj.lean#L60-L75

import Definitions.hex_28.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_CjApply
import Definitions.hex_6f.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NormsAndPolarizations_SgConjConj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_0a.hex_cb.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sign
import Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_G_Joints_HomD_sign
import Theorems.hex_7a.hex_db.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sign
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.HV UpperTheory.V.Th UpperTheory.V.Th.Nm GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.Nm.sign :
    ∀ {l : ℕ} [Fact l.Prime] {n : ℕ} (F : GFrame l) (c : Coef l) (ρ : F.G₀ →* GL (Fin n) (Qbar l)) (P : GL (Fin n) (Qbar l)), Submodule.span (Qbar l) (Set.range (mat ρ)) = ⊤ → F.IsForm c.O n ρ P → (P : Matrix (Fin n) (Fin n) (Qbar l))ᵀ = P ∨ (P : Matrix (Fin n) (Fin n) (Qbar l))ᵀ = -P := by sorry
