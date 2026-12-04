-- Prove2me | Theorems.hex_1f.hex_62.Thm_GlobalTheory_Mem_R3_DefLatBC_lvlIdem_baseChange
-- name    : GlobalTheory.Mem.R3.DefLatBC.lvlIdem_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:16.365612+00:00
-- url     : https://prove2.me/theorems/1f62a666-c6bf-5313-96b5-b50a61d2c5de
-- title:
--   Def Lat BC: lvl Idem base Change
-- statement:
--   The Def Lat BC construction uses the lvl Idem base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L351-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L351-L364

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
variable (φ : K →+* K') (e : G ≃* G') (S : CSD K) (r : Representation K G S.Forms) (S' : CSD K') (r' : Representation K' G' S'.Forms)
  (C : Matrix (Fin S'.dim) (Fin S.dim) K') (hact : ∀ g : G, S'.actMat r' (e g) * C = C * (S.actMat r g).map φ)
include hact

theorem GlobalTheory.Mem.R3.DefLatBC.lvlIdem_baseChange (P : Subgroup G) (ψ : P →* Kˣ) (ψ' : P.map e.toMonoidHom →* K'ˣ)
    (hψ : ∀ h : P, ((ψ' ⟨e h, Subgroup.mem_map_of_mem e.toMonoidHom h.2⟩ : K'ˣ) : K') = φ (ψ h : K)) :
    S'.gaMat r' (lvlIdem (P.map e.toMonoidHom) ψ') * C = C * (S.gaMat r (lvlIdem P ψ)).map φ := by sorry
