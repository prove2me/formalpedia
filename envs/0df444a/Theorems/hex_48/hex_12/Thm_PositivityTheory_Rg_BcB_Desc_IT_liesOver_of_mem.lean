-- Prove2me | Theorems.hex_48.hex_12.Thm_PositivityTheory_Rg_BcB_Desc_IT_liesOver_of_mem
-- name    : PositivityTheory.Rg.BcB.Desc.IT.liesOver_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:11.386133+00:00
-- url     : https://prove2.me/theorems/4812fbd6-419f-5032-b384-86e1478b4389
-- title:
--   IT: lies Over of mem
-- statement:
--   The IT construction uses the lies Over of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean#L36-L37

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_e6.hex_19.Thm_Formalism_MainNotions_J_liesOver_of_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.IT
variable {K : Type} [Field K] [NumberField K]

theorem PositivityTheory.Rg.BcB.Desc.IT.liesOver_of_mem (P : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (hm : (p : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by sorry
