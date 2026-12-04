-- Prove2me | Theorems.hex_17.hex_64.Thm_Formalism_L2_Col_xtTilH_be
-- name    : Formalism.L2.Col.xtTilH_be
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:46:28.652478+00:00
-- url     : https://prove2.me/theorems/1764594e-c208-5d32-bd2c-c07344dfdd01
-- title:
--   Col: xt Til H be
-- statement:
--   The Col construction uses the xt Til H be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtLamGvSCongr.lean#L197-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtLamGvSCongr.lean#L197-L220

import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
import Definitions.hex_bf.hex_33.Def_Formalism_LocalToGlobal_Columns_XtLamGvSCongr
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Classical

theorem Formalism.L2.Col.xtTilH_be (hN : N = n + 1) (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (w : SG) (v : Sp E N) (hv : v ∈ (DecoSet.tilH (ST := ST) hN pi d).1.at w.1) (i : Fin N) :
    (DecoSet.tilH (ST := ST) hN pi d).1.be w v i =
      if h : i.1 < n then d.1.be w (fun i : Fin n => v ⟨i.1, by omega⟩) ⟨i.1, h⟩
      else redP w.1 (v ⟨n, by omega⟩ / algebraMap (𝓞 E) E pi) := by sorry
