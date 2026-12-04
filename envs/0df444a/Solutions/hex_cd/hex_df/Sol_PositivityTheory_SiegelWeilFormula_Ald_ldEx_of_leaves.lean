-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.ldEx_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:07.617725+00:00
-- url     : https://prove2.me/submissions/ff54bb25-0899-4c1b-8af4-fcddb6ecd586

import Definitions.hex_73.hex_b4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_Em0Injective
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_1d.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_Ald_em0_injective
import Theorems.hex_1b.hex_95.Thm_PositivityTheory_SiegelWeilFormula_Ald_ne_last_iff_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
namespace PositivityTheory.SiegelWeilFormula.Ald
theorem _root_.solution (h1 : YFrame) (h2 : JEx) (h3 : KStd) (h4 : HgtPull) (h5 : ModelEx) : TAll → AuxiliaryPrimeFunction → LDEx := by
  intro hT hA F E _ _ _ _ _ σ d hd
  have h : d.n - 1 + 1 = d.n := by omega
  obtain ⟨Y, b, ε, hsign, hframe, hdb, hb⟩ := h1 F E σ d (d.n - 1) h (by omega)
  obtain ⟨j, hj⟩ := h2 F E σ d (d.n - 1) h Y b ε hdb hb
  have hK := h3 F E σ d (d.n - 1) h Y b j hframe hj
  have hH := h4 F E σ d (d.n - 1) h Y b j (by omega) hsign hframe hj
  obtain ⟨κ, hκ, dd, om, S, l, hdbl, hres⟩ :=
    h5 hT hA F E σ d (d.n - 1) h Y b j (by omega) hsign hframe ⟨ε, hdb, hb⟩ hj
  exact ⟨{
      n := d.n - 1, Y := Y, κ := κ, fin := hκ, dd := dd, om := om, S := S, l := l, b := b
      K := d.K.comap j, a := d.a ∘ j
      ok := {
        good := d.ok.good, hm := d.ok.hm, hn := by omega, aniso := d.ok.aniso, sign := hsign
        hecke := d.ok.hecke, res := d.ok.res, dbl := hdbl, frame := hframe, stdK := hK, hgt := hH
        haar := d.ok.haar, dom := d.ok.dom }
      i₀ := i0 h, em := em0 h, inj := em0_injective h, rng := ne_last_iff_mem_range h, j := j, cont := hj.1
      j_in := hj.2.1, j_out := hj.2.2, res := hres }⟩
end PositivityTheory.SiegelWeilFormula.Ald
