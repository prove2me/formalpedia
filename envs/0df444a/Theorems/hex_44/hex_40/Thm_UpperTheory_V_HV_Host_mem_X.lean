-- Prove2me | Theorems.hex_44.hex_40.Thm_UpperTheory_V_HV_Host_mem_X
-- name    : UpperTheory.V.HV.Host.mem_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:45.505186+00:00
-- url     : https://prove2.me/theorems/444009b4-64ea-5099-b28e-5dc2d06030c5
-- title:
--   Host: mem X
-- statement:
--   The Host construction uses the mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/DirichletPrimeToLPartMulLPowerPart.lean#L191-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/DirichletPrimeToLPartMulLPowerPart.lean#L191-L192

import Definitions.hex_45.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaFamMono
import Definitions.hex_9f.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ExistsO
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base UpperTheory.Top
open UpperTheory UpperTheory.V UpperTheory.V.HV
attribute [instance] Coef.dvr Coef.fin
open UpperTheory.V.HV.Host
variable (h : Host)

theorem UpperTheory.V.HV.Host.mem_X {l : ℕ} [Fact l.Prime] {c : Coef l} {e : ℕ} {ψ : DirichletCharacter c.O h.N} :
    ψ ∈ h.X c e ↔ h.IsChar ψ ∧ PsiEven e ψ := by sorry
