-- Prove2me | Theorems.hex_23.hex_6d.Thm_Formalism_L2_Col_xtTilH_mem
-- name    : Formalism.L2.Col.xtTilH_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:45:46.150115+00:00
-- url     : https://prove2.me/theorems/236df08c-0c73-58ed-b3b8-1ef6e464fe19
-- title:
--   Col: xt Til H mem
-- statement:
--   The Col construction uses the xt Til H mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtLamGvSCongr.lean#L180-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtLamGvSCongr.lean#L180-L193

import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_bf.hex_33.Def_Formalism_LocalToGlobal_Columns_XtLamGvSCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.xtTilH_mem (hN : N = n + 1) (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (w : HeightOneSpectrum (𝓞 E)) (v : Sp E N) :
    v ∈ (DecoSet.tilH (ST := ST) hN pi d).1.at w ↔
      (fun i : Fin n => v ⟨i.1, by omega⟩) ∈ d.1.at w ∧ IntAt w (v ⟨n, by omega⟩) := by sorry
