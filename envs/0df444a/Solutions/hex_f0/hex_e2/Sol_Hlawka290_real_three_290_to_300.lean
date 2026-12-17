-- Prove2me | solution 1 for Hlawka290.real_three_290_to_300
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T16:02:34.84383+00:00
-- url     : https://prove2.me/submissions/6b7e1be8-eff4-449a-b3a0-918dc086ac35

import Definitions.hex_5d.hex_2f.Def_HlawkaPeakActivation
import Definitions.hex_0f.hex_14.Def_HlawkaPeakSquareNormalize
import Definitions.hex_4f.hex_ac.Def_Hlawka300BridgeLeadingSplit
import Definitions.hex_8c.hex_a3.Def_Hlawka290CompactAnalytic
import Definitions.hex_66.hex_9f.Def_Hlawka290SignedRayChecker
import Definitions.hex_5b.hex_b0.Def_Hlawka290CompactReduction
import Definitions.hex_51.hex_33.Def_Hlawka290CompactHull00To10
import Definitions.hex_67.hex_81.Def_Hlawka290CompactHull10To20
import Definitions.hex_4c.hex_2c.Def_Hlawka290CompactHull20To30
import Definitions.hex_62.hex_93.Def_Hlawka290CompactHull30To34
import Definitions.hex_1d.hex_40.Def_Hlawka290CompactHull34To40
import Definitions.hex_8c.hex_04.Def_Hlawka290CompactHull40To49
import Definitions.hex_0a.hex_c9.Def_Hlawka290CompactWeight00
import Definitions.hex_3e.hex_42.Def_Hlawka290CompactWeight01
import Definitions.hex_04.hex_94.Def_Hlawka290CompactWeight02
import Definitions.hex_5f.hex_d6.Def_Hlawka290CompactWeight03
import Definitions.hex_9f.hex_df.Def_Hlawka290CompactWeight04
import Definitions.hex_db.hex_97.Def_Hlawka290CompactWeight05
import Definitions.hex_34.hex_62.Def_Hlawka290CompactWeight06
import Definitions.hex_fb.hex_b8.Def_Hlawka290CompactWeight07
import Definitions.hex_b5.hex_32.Def_Hlawka290CompactWeight08
import Definitions.hex_c3.hex_f4.Def_Hlawka290CompactWeight09
import Definitions.hex_cd.hex_9e.Def_Hlawka290CompactWeight10
import Definitions.hex_80.hex_cd.Def_Hlawka290CompactWeight11
import Definitions.hex_83.hex_b4.Def_Hlawka290CompactWeight12
import Definitions.hex_f2.hex_9e.Def_Hlawka290CompactWeight13
import Definitions.hex_8d.hex_a6.Def_Hlawka290CompactWeight14
import Theorems.hex_8e.hex_f8.Thm_Hlawka290_frame_290_bounds
import Mathlib.Tactic


section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000
open scoped BigOperators
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal.BridgeCone.Late
noncomputable section
namespace Zone00
def low : Fin 4 → ℚ := ![(43/100:ℚ), (0:ℚ), (0:ℚ), (1/50:ℚ)]
def high : Fin 4 → ℚ := ![(471/1000:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((59/39:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(62425355626216118811/730145838926158265000:ℝ)*(1-2*w 0))
end Zone00

namespace Zone01
def low : Fin 4 → ℚ := ![(43/100:ℚ), (0:ℚ), (0:ℚ), (1/50:ℚ)]
def high : Fin 4 → ℚ := ![(471/1000:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((59/39:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(502401952589801/4714573134615000:ℝ)*(1-2*w 0))
end Zone01

namespace Zone02
def low : Fin 4 → ℚ := ![(8/25:ℚ), (0:ℚ), (0:ℚ), (1/25:ℚ)]
def high : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(119330352848143638/1404126613319535125:ℝ)*(1-2*w 0))
end Zone02

namespace Zone03
def low : Fin 4 → ℚ := ![(9/25:ℚ), (0:ℚ), (0:ℚ), (3/100:ℚ)]
def high : Fin 4 → ℚ := ![(43/100:ℚ), (1/2:ℚ), (1/2:ℚ), (9/100:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(476568958154892651/5616506453278140500:ℝ)*(1-2*w 0))
end Zone03

namespace Zone04
def low : Fin 4 → ℚ := ![(39/100:ℚ), (0:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(43/100:ℚ), (29/100:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(476568958154892651/5616506453278140500:ℝ)*(1-2*w 0))
end Zone04

namespace Zone05
def low : Fin 4 → ℚ := ![(8/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((59/39:ℚ):ℝ)≤q ∧ q≤((117/77:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(897167798625741667/9269226782339969250:ℝ)*(1-2*w 0))
end Zone05

namespace Zone06
def low : Fin 4 → ℚ := ![(8/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((119/79:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(43305264808401558/367741925178915125:ℝ)*(1-2*w 0))
end Zone06

namespace Zone07
def low : Fin 4 → ℚ := ![(8/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((117/77:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(18614782591072725627/216235498451208409250:ℝ)*(1-2*w 0))
end Zone07

namespace Zone08
def low : Fin 4 → ℚ := ![(8/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(9/25:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((119/79:ℚ):ℝ)≤q ∧ q≤((59/39:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(1999103529524507/18622563881729250:ℝ)*(1-2*w 0))
end Zone08

namespace Zone09
def low : Fin 4 → ℚ := ![(9/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(43/100:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((59/39:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(6248264956559961213/73014583892615826500:ℝ)*(1-2*w 0))
end Zone09

namespace Zone10
def low : Fin 4 → ℚ := ![(9/25:ℚ), (29/100:ℚ), (0:ℚ), (9/100:ℚ)]
def high : Fin 4 → ℚ := ![(43/100:ℚ), (1/2:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((59/39:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(50298633607633/471457313461500:ℝ)*(1-2*w 0))
end Zone10

namespace Zone11
def low : Fin 4 → ℚ := ![(9/26:ℚ), (0:ℚ), (0:ℚ), (72/839:ℚ)]
def high : Fin 4 → ℚ := ![(351/839:ℚ), (29/104:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((59/39:ℚ):ℝ)≤q ∧ q≤((117/77:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(62506012677333/644745621520000:ℝ)*(1-2*w 0))
end Zone11

namespace Zone12
def low : Fin 4 → ℚ := ![(9/26:ℚ), (0:ℚ), (0:ℚ), (72/839:ℚ)]
def high : Fin 4 → ℚ := ![(351/839:ℚ), (29/104:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((3/2:ℚ):ℝ)≤q ∧ q≤((119/79:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(11312237805972383/94510350608000000:ℝ)*(1-2*w 0))
end Zone12

namespace Zone13
def low : Fin 4 → ℚ := ![(9/26:ℚ), (0:ℚ), (0:ℚ), (72/839:ℚ)]
def high : Fin 4 → ℚ := ![(351/839:ℚ), (29/104:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((117/77:ℚ):ℝ)≤q ∧ q≤((29/19:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(2210730893379/26553349418750:ℝ)*(1-2*w 0))
end Zone13

namespace Zone14
def low : Fin 4 → ℚ := ![(9/26:ℚ), (0:ℚ), (0:ℚ), (72/839:ℚ)]
def high : Fin 4 → ℚ := ![(351/839:ℚ), (29/104:ℚ), (1/2:ℚ), (1/4:ℚ)]

def Pays : Prop := ∀ {{q : ℝ}}, ((119/79:ℚ):ℝ)≤q ∧ q≤((59/39:ℚ):ℝ) → ∀ w : Fin 4 → ℝ,
  w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ) →
  ScalarBudget q w (1+(1231081846146817/11340565442700000:ℝ)*(1-2*w 0))
end Zone14

theorem reject00 (pay : Zone00.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (59/20:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (471/1000:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((59/39:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (59/39:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (471/1000:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone00.low i:ℝ))
      (fun i => (Zone00.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((471/1000:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (59/39:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (59/39:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject01 (pay : Zone01.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (59/20:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (43/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (471/1000:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/50:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(59/20:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((59/39:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (59/39:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (471/1000:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone01.low i:ℝ))
      (fun i => (Zone01.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((43/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((471/1000:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/50:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (1681887/1562500:ℝ)) (floor2 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject02 (pay : Zone02.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/25:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (9/25:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone02.low i:ℝ))
      (fun i => (Zone02.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/25:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject03 (pay : Zone03.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (3/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (9/100:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (43/100:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone03.low i:ℝ))
      (fun i => (Zone03.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((3/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((9/100:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject04 (pay : Zone04.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (39/100:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (29/100:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (43/100:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone04.low i:ℝ))
      (fun i => (Zone04.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((39/100:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/100:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject05 (pay : Zone05.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (117/40:ℝ) ≤ p) (hb : p ≤ (59/20:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(117/40:ℝ)) ha hb
  have band : ((59/39:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((117/77:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (59/39:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (117/77:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (9/25:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone05.low i:ℝ))
      (fun i => (Zone05.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (59/39:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (59/39:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (53404773/50000000:ℝ)) (floor1 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject06 (pay : Zone06.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (119/40:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(119/40:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((119/79:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (119/79:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (9/25:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone06.low i:ℝ))
      (fun i => (Zone06.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (54239611/50000000:ℝ)) (floor3 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject07 (pay : Zone07.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (117/40:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((117/77:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (117/77:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (9/25:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone07.low i:ℝ))
      (fun i => (Zone07.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (117/77:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (117/77:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject08 (pay : Zone08.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (59/20:ℝ) ≤ p) (hb : p ≤ (119/40:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (8/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (9/25:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(59/20:ℝ)) ha hb
  have band : ((119/79:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((59/39:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (119/79:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (59/39:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (9/25:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone08.low i:ℝ))
      (fun i => (Zone08.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((8/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((9/25:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (119/79:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (119/79:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (1681887/1562500:ℝ)) (floor2 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject09 (pay : Zone09.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (59/20:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((59/39:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (59/39:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (29/19:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (43/100:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone09.low i:ℝ))
      (fun i => (Zone09.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (59/39:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (59/39:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject10 (pay : Zone10.Pays) {p : ℝ} {P : PairSignMatrix} (ha : (59/20:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (w : Fin 4 → ℝ) (same : w = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (9/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (43/100:ℝ))
    (h1l : (29/100:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (9/100:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(59/20:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((59/39:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  have qlow : (3/2:ℝ) ≤ p/(p-1) := by norm_num at qa ⊢; exact qa
  have qhigh : p/(p-1) ≤ (59/39:ℝ) := by norm_num at qb ⊢; exact qb
  have peak : w 0 ≤ (43/100:ℝ) := h0r
  have budget := pay band w
  have inside : w ∈ sortedWeightBox (fun i => (Zone10.low i:ℝ))
      (fun i => (Zone10.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((9/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((43/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((29/100:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((9/100:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := budget inside
  rw [same] at peak result order
  apply bad.not_ge
  apply sharp_deficit_of_sorted_quadratic_dual_floor dual mass σ order
    ((by norm_num : (3/2:ℝ) ≤ (3/2:ℝ)).trans qlow) (qhigh.trans (by norm_num))
    (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) qlow
    (by norm_num : (1:ℝ) ≤ (1681887/1562500:ℝ)) (floor2 ha)
    (by norm_num) peak (by norm_num)
  norm_num at result ⊢
  exact result

theorem reject11 (pay : Zone11.Pays) {p : ℝ} {P : PairSignMatrix}
    (ha : (117/40:ℝ) ≤ p) (hb : p ≤ (59/20:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (v : Fin 4 → ℝ) (same : v = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone v) (total : (∑ i,v i)=1)
    (fix0 : σ 0=0) (lo : 8/25 ≤ v 0) (hi : v 0 ≤ 39/100)
    (second : v 1 ≤ 29/100) (tail : 9/100 ≤ v 3) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(117/40:ℝ)) ha hb
  have band : ((59/39:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((117/77:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  let w := tilt v
  obtain ⟨sorted,sm,h0l,h0r,h1l,h1r,h2l,h2r,h3l,h3r⟩ := tilt_rectangle order total lo hi second tail
  have inside : w ∈ sortedWeightBox (fun i => (Zone11.low i:ℝ))
      (fun i => (Zone11.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using sm,?_,sorted⟩
    intro i
    fin_cases i
    · change ((9/26:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((351/839:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/104:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((72/839:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := pay band w inside
  have first : v 0 = endpointNormalizedFourWeights p P 0 := by rw [same,Function.comp_apply,fix0]
  have fixed : w=tilt (endpointNormalizedFourWeights p P) ∘ σ := by
    rw [← tilt_permute fix0,← same]
  have pivot : w 0=tilt (endpointNormalizedFourWeights p P) 0 := by rw [fixed,Function.comp_apply,fix0]
  have gain := cyclic_gain (by norm_num : (0:ℝ) < (53404773/50000000:ℝ)) (floor1 ha)
    (by norm_num : (511269/8051269:ℝ) ≤ ((53404773/50000000:ℝ)-1)/(53404773/50000000:ℝ))
  have small : (14/15:ℝ)^p ≤ (163451/200000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<14/15) (by norm_num) ha).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(14/15:ℝ)) (by norm_num : (0:ℝ)≤(163451/200000:ℝ)) 117 40 (by norm_num) (by norm_num))
  have large : (21/20:ℝ)^p ≤ (230961/200000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤21/20) hb).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(21/20:ℝ)) (by norm_num : (0:ℝ)≤(230961/200000:ℝ)) 59 20 (by norm_num) (by norm_num))
  rw [fixed] at result
  have price := scalarBudget_of_weight_permutation σ result
  apply bad.not_ge
  apply tilted_sharp_deficit dual mass (by rw [← first];linarith only [hi]) gain price
  change 9/26 ≤ w 0 at h0l
  change w 0 ≤ 351/839 at h0r
  rw [pivot] at h0l h0r
  simp only [Function.comp_apply,fix0]
  apply tilt_coefficients (C:=(8508116092043/9419984730000:ℝ)) (D:=(3400009826991/3099738565000:ℝ)) dual.symm.lt.le
    (by linarith only [h0l]) (by linarith only [h0r]) small large
  · linarith only [qa,qb]
  · linarith only [qa,qb]
  · linarith only [h0l,h0r]


theorem reject12 (pay : Zone12.Pays) {p : ℝ} {P : PairSignMatrix}
    (ha : (119/40:ℝ) ≤ p) (hb : p ≤ (3:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (v : Fin 4 → ℝ) (same : v = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone v) (total : (∑ i,v i)=1)
    (fix0 : σ 0=0) (lo : 8/25 ≤ v 0) (hi : v 0 ≤ 39/100)
    (second : v 1 ≤ 29/100) (tail : 9/100 ≤ v 3) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(119/40:ℝ)) ha hb
  have band : ((3/2:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((119/79:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  let w := tilt v
  obtain ⟨sorted,sm,h0l,h0r,h1l,h1r,h2l,h2r,h3l,h3r⟩ := tilt_rectangle order total lo hi second tail
  have inside : w ∈ sortedWeightBox (fun i => (Zone12.low i:ℝ))
      (fun i => (Zone12.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using sm,?_,sorted⟩
    intro i
    fin_cases i
    · change ((9/26:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((351/839:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/104:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((72/839:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := pay band w inside
  have first : v 0 = endpointNormalizedFourWeights p P 0 := by rw [same,Function.comp_apply,fix0]
  have fixed : w=tilt (endpointNormalizedFourWeights p P) ∘ σ := by
    rw [← tilt_permute fix0,← same]
  have pivot : w 0=tilt (endpointNormalizedFourWeights p P) 0 := by rw [fixed,Function.comp_apply,fix0]
  have gain := cyclic_gain (by norm_num : (0:ℝ) < (54239611/50000000:ℝ)) (floor3 ha)
    (by norm_num : (5750847/74770847:ℝ) ≤ ((54239611/50000000:ℝ)-1)/(54239611/50000000:ℝ))
  have small : (14/15:ℝ)^p ≤ (814441/1000000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<14/15) (by norm_num) ha).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(14/15:ℝ)) (by norm_num : (0:ℝ)≤(814441/1000000:ℝ)) 119 40 (by norm_num) (by norm_num))
  have large : (21/20:ℝ)^p ≤ (578813/500000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤21/20) hb).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(21/20:ℝ)) (by norm_num : (0:ℝ)≤(578813/500000:ℝ)) 3 1 (by norm_num) (by norm_num))
  rw [fixed] at result
  have price := scalarBudget_of_weight_permutation σ result
  apply bad.not_ge
  apply tilted_sharp_deficit dual mass (by rw [← first];linarith only [hi]) gain price
  change 9/26 ≤ w 0 at h0l
  change w 0 ≤ 351/839 at h0r
  rw [pivot] at h0l h0r
  simp only [Function.comp_apply,fix0]
  apply tilt_coefficients (C:=(132359556598473/149541694000000:ℝ)) (D:=(82486482551639/73836211412500:ℝ)) dual.symm.lt.le
    (by linarith only [h0l]) (by linarith only [h0r]) small large
  · linarith only [qa,qb]
  · linarith only [qa,qb]
  · linarith only [h0l,h0r]


theorem reject13 (pay : Zone13.Pays) {p : ℝ} {P : PairSignMatrix}
    (ha : (29/10:ℝ) ≤ p) (hb : p ≤ (117/40:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (v : Fin 4 → ℝ) (same : v = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone v) (total : (∑ i,v i)=1)
    (fix0 : σ 0=0) (lo : 8/25 ≤ v 0) (hi : v 0 ≤ 39/100)
    (second : v 1 ≤ 29/100) (tail : 9/100 ≤ v 3) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(29/10:ℝ)) ha hb
  have band : ((117/77:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((29/19:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  let w := tilt v
  obtain ⟨sorted,sm,h0l,h0r,h1l,h1r,h2l,h2r,h3l,h3r⟩ := tilt_rectangle order total lo hi second tail
  have inside : w ∈ sortedWeightBox (fun i => (Zone13.low i:ℝ))
      (fun i => (Zone13.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using sm,?_,sorted⟩
    intro i
    fin_cases i
    · change ((9/26:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((351/839:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/104:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((72/839:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := pay band w inside
  have first : v 0 = endpointNormalizedFourWeights p P 0 := by rw [same,Function.comp_apply,fix0]
  have fixed : w=tilt (endpointNormalizedFourWeights p P) ∘ σ := by
    rw [← tilt_permute fix0,← same]
  have pivot : w 0=tilt (endpointNormalizedFourWeights p P) 0 := by rw [fixed,Function.comp_apply,fix0]
  have gain := cyclic_gain (by norm_num : (0:ℝ) < (105985909/100000000:ℝ)) (floor0 ha)
    (by norm_num : (1197/21197:ℝ) ≤ ((105985909/100000000:ℝ)-1)/(105985909/100000000:ℝ))
  have small : (14/15:ℝ)^p ≤ (409333/500000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<14/15) (by norm_num) ha).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(14/15:ℝ)) (by norm_num : (0:ℝ)≤(409333/500000:ℝ)) 29 10 (by norm_num) (by norm_num))
  have large : (21/20:ℝ)^p ≤ (1153397/1000000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤21/20) hb).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(21/20:ℝ)) (by norm_num : (0:ℝ)≤(1153397/1000000:ℝ)) 117 40 (by norm_num) (by norm_num))
  rw [fixed] at result
  have price := scalarBudget_of_weight_permutation σ result
  apply bad.not_ge
  apply tilted_sharp_deficit dual mass (by rw [← first];linarith only [hi]) gain price
  change 9/26 ≤ w 0 at h0l
  change w 0 ≤ 351/839 at h0r
  rw [pivot] at h0l h0r
  simp only [Function.comp_apply,fix0]
  apply tilt_coefficients (C:=(18623368399/20402112500:ℝ)) (D:=(43741173791/40274300000:ℝ)) dual.symm.lt.le
    (by linarith only [h0l]) (by linarith only [h0r]) small large
  · linarith only [qa,qb]
  · linarith only [qa,qb]
  · linarith only [h0l,h0r]


theorem reject14 (pay : Zone14.Pays) {p : ℝ} {P : PairSignMatrix}
    (ha : (59/20:ℝ) ≤ p) (hb : p ≤ (119/40:ℝ))
    (bad : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0) (σ : Fin 4 ≃ Fin 4)
    (mass : 0 < endpointFourMass p P) (v : Fin 4 → ℝ) (same : v = endpointNormalizedFourWeights p P ∘ σ)
    (order : Antitone v) (total : (∑ i,v i)=1)
    (fix0 : σ 0=0) (lo : 8/25 ≤ v 0) (hi : v 0 ≤ 39/100)
    (second : v 1 ≤ 29/100) (tail : 9/100 ≤ v 3) : False := by
  obtain ⟨dual,qa,qb⟩ := sharp_dual_band (by norm_num : (1:ℝ)<(59/20:ℝ)) ha hb
  have band : ((119/79:ℚ):ℝ) ≤ p/(p-1) ∧ p/(p-1) ≤ ((59/39:ℚ):ℝ) := by
    norm_num at qa qb ⊢
    exact ⟨qa,qb⟩
  let w := tilt v
  obtain ⟨sorted,sm,h0l,h0r,h1l,h1r,h2l,h2r,h3l,h3r⟩ := tilt_rectangle order total lo hi second tail
  have inside : w ∈ sortedWeightBox (fun i => (Zone14.low i:ℝ))
      (fun i => (Zone14.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using sm,?_,sorted⟩
    intro i
    fin_cases i
    · change ((9/26:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((351/839:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((29/104:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((72/839:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  have result := pay band w inside
  have first : v 0 = endpointNormalizedFourWeights p P 0 := by rw [same,Function.comp_apply,fix0]
  have fixed : w=tilt (endpointNormalizedFourWeights p P) ∘ σ := by
    rw [← tilt_permute fix0,← same]
  have pivot : w 0=tilt (endpointNormalizedFourWeights p P) 0 := by rw [fixed,Function.comp_apply,fix0]
  have gain := cyclic_gain (by norm_num : (0:ℝ) < (1681887/1562500:ℝ)) (floor2 ha)
    (by norm_num : (2588067/36808067:ℝ) ≤ ((1681887/1562500:ℝ)-1)/(1681887/1562500:ℝ))
  have small : (14/15:ℝ)^p ≤ (815847/1000000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<14/15) (by norm_num) ha).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(14/15:ℝ)) (by norm_num : (0:ℝ)≤(815847/1000000:ℝ)) 59 20 (by norm_num) (by norm_num))
  have large : (21/20:ℝ)^p ≤ (578107/500000:ℝ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤21/20) hb).trans
    simpa using (power_bound (by norm_num : (0:ℝ)≤(21/20:ℝ)) (by norm_num : (0:ℝ)≤(578107/500000:ℝ)) 119 40 (by norm_num) (by norm_num))
  rw [fixed] at result
  have price := scalarBudget_of_weight_permutation σ result
  apply bad.not_ge
  apply tilted_sharp_deficit dual mass (by rw [← first];linarith only [hi]) gain price
  change 9/26 ≤ w 0 at h0l
  change w 0 ≤ 351/839 at h0r
  rw [pivot] at h0l h0r
  simp only [Function.comp_apply,fix0]
  apply tilt_coefficients (C:=(194963346886753/218087796975000:ℝ)) (D:=(39735761343331/35887865325000:ℝ)) dual.symm.lt.le
    (by linarith only [h0l]) (by linarith only [h0r]) small large
  · linarith only [qa,qb]
  · linarith only [qa,qb]
  · linarith only [h0l,h0r]



end
end HlawkaSchatten.MiddlePrimal.BridgeCone.Late
end


section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000
open scoped BigOperators
open Set HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal.BridgeCone.Late
noncomputable section

theorem cap_of_budgets {p κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3}
    {s : Fin 3 → Fin 3 → Bool}
    (lo : 29/10 ≤ p) (hi : p ≤ 3) (fr : Frame p)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s)
    (pay00 : Zone00.Pays)
    (pay01 : Zone01.Pays)
    (pay02 : Zone02.Pays)
    (pay03 : Zone03.Pays)
    (pay04 : Zone04.Pays)
    (pay05 : Zone05.Pays)
    (pay06 : Zone06.Pays)
    (pay07 : Zone07.Pays)
    (pay08 : Zone08.Pays)
    (pay09 : Zone09.Pays)
    (pay10 : Zone10.Pays)
    (pay11 : Zone11.Pays)
    (pay12 : Zone12.Pays)
    (pay13 : Zone13.Pays)
    (pay14 : Zone14.Pays) :
    lpNorm p (pairOrbitTotal P) ≤ (8/17)*(∑ i,lpNorm p (pairOrbitRow P i)) := by
  by_contra! heavy
  obtain ⟨σ,mass,fix0,order,total,lower,upper,floor⟩ := sorted_large lo hi fr state chart heavy.le
  let w := endpointNormalizedFourWeights p P ∘ σ
  change Antitone w at order
  change (∑ i,w i)=1 at total
  change 8/25 ≤ w 0 at lower
  change w 0 ≤ 471/1000 at upper
  change 247/2000 - 869/4000*w 0 ≤ w 3 at floor
  have h1 := order (show (0:Fin 4) ≤ 1 by decide)
  have h2 := order (show (1:Fin 4) ≤ 2 by decide)
  have h3 := order (show (2:Fin 4) ≤ 3 by decide)
  have smallest : w 3 ≤ 1/4 := by
    rw [Fin.sum_univ_four] at total
    linarith only [total,h1,h2,h3]
  have first : 1/50 ≤ w 3 := by linarith only [floor,upper]
  have n1 : 0 ≤ w 1 := by linarith only [first,h2,h3]
  have n2 : 0 ≤ w 2 := by linarith only [first,h3]
  have u1 : w 1 ≤ 1/2 := by linarith only [upper,h1]
  have u2 : w 2 ≤ 1/2 := by linarith only [u1,h2]
  rcases le_total (43/100:ℝ) (w 0) with edge | inside
  · rcases le_total p (59/20:ℝ) with edge00 | next00
    · exact reject00 pay00 lo edge00 state.negative σ mass w rfl order total edge upper n1 u1 n2 u2 first smallest
    exact reject01 pay01 next00 hi state.negative σ mass w rfl order total edge upper n1 u1 n2 u2 first smallest
  rcases le_total (w 3) (9/100:ℝ) with thin | thick
  · rcases le_total (w 0) (9/25:ℝ) with small | large
    · have l3 : 1/25 ≤ w 3 := by linarith only [floor,small]
      exact reject02 pay02 lo hi state.negative σ mass w rfl order total lower small n1 u1 n2 u2 l3 thin
    · have l3 : 3/100 ≤ w 3 := by linarith only [floor,inside]
      exact reject03 pay03 lo hi state.negative σ mass w rfl order total large inside n1 u1 n2 u2 l3 thin
  rcases le_total (w 1) (29/100:ℝ) with smallSecond | largeSecond
  · rcases le_total (39/100:ℝ) (w 0) with right | core
    · exact reject04 pay04 lo hi state.negative σ mass w rfl order total right inside n1 smallSecond n2 u2 thick smallest
    rcases le_total p (117/40:ℝ) with edge13 | next13
    · exact reject13 pay13 lo edge13 state.negative σ mass w rfl order total fix0 lower core smallSecond thick
    rcases le_total p (59/20:ℝ) with edge11 | next11
    · exact reject11 pay11 next13 edge11 state.negative σ mass w rfl order total fix0 lower core smallSecond thick
    rcases le_total p (119/40:ℝ) with edge14 | next14
    · exact reject14 pay14 next11 edge14 state.negative σ mass w rfl order total fix0 lower core smallSecond thick
    exact reject12 pay12 next14 hi state.negative σ mass w rfl order total fix0 lower core smallSecond thick
  rcases le_total (w 0) (9/25:ℝ) with small | large
  · rcases le_total p (117/40:ℝ) with edge07 | next07
    · exact reject07 pay07 lo edge07 state.negative σ mass w rfl order total lower small largeSecond u1 n2 u2 thick smallest
    rcases le_total p (59/20:ℝ) with edge05 | next05
    · exact reject05 pay05 next07 edge05 state.negative σ mass w rfl order total lower small largeSecond u1 n2 u2 thick smallest
    rcases le_total p (119/40:ℝ) with edge08 | next08
    · exact reject08 pay08 next05 edge08 state.negative σ mass w rfl order total lower small largeSecond u1 n2 u2 thick smallest
    exact reject06 pay06 next08 hi state.negative σ mass w rfl order total lower small largeSecond u1 n2 u2 thick smallest
  · rcases le_total p (59/20:ℝ) with edge09 | next09
    · exact reject09 pay09 lo edge09 state.negative σ mass w rfl order total large inside largeSecond u1 n2 u2 thick smallest
    exact reject10 pay10 next09 hi state.negative σ mass w rfl order total large inside largeSecond u1 n2 u2 thick smallest


end
end HlawkaSchatten.MiddlePrimal.BridgeCone.Late
end


section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option Elab.async false

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open scoped BigOperators
namespace HlawkaSchatten.MiddlePrimal.BridgeCone.Late


/-- Any negative minimizer with a light total enters the contact box,
and any heavier total is excluded by the fifteen scalar budgets. -/
theorem real_of_contact_and_budgets {p : ℝ}
    (lo : 29/10 ≤ p) (hi : p ≤ 3) (fr : Frame p)
    (contact : ∀ X : Triple, ClosedCyclicBox (71339/100000) (4271/4000) (41/50) (59/50) X →
      averageOffDiagonal X = 1 → 0 ≤ tripleDeficit p (cyclicConstant p) X)
    (pay00 : Zone00.Pays)
    (pay01 : Zone01.Pays)
    (pay02 : Zone02.Pays)
    (pay03 : Zone03.Pays)
    (pay04 : Zone04.Pays)
    (pay05 : Zone05.Pays)
    (pay06 : Zone06.Pays)
    (pay07 : Zone07.Pays)
    (pay08 : Zone08.Pays)
    (pay09 : Zone09.Pays)
    (pay10 : Zone10.Pays)
    (pay11 : Zone11.Pays)
    (pay12 : Zone12.Pays)
    (pay13 : Zone13.Pays)
    (pay14 : Zone14.Pays) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  have hp : 1 < p := by linarith only [lo]
  have above : Real.log 3 / Real.log (3/2) < p := by
    linarith only [activation_lt_271,lo]
  have close {κ : ℝ} {P : PairSignMatrix} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
      (state : GlobalPairFailure p (cyclicConstant p) κ P)
      (chart : OrderedChart p 1 3 (2/3) (pairOrbitRow P) o s) : False := by
    have paid := cap_of_budgets lo hi fr state chart pay00 pay01 pay02 pay03 pay04 pay05 pay06 pay07 pay08 pay09 pay10 pay11 pay12 pay13 pay14
    have cap : Peak.TotalCap (8/17) p P := by
      unfold Peak.TotalCap
      push_cast
      exact paid
    have fits := fits_whole290 lo hi fr.2.1.le
    obtain ⟨Y,box,bad⟩ := enter_box fits state.negative chart cap
    have nonzero : Y≠0 := by
      intro eq
      rw [eq] at bad
      simp [tripleDeficit,hlawkaDeficit,lpNorm_zero (zero_lt_one.trans hp)] at bad
    exact bad.not_ge (Peak.relative310Box.sound (zero_lt_one.trans hp) zero_lt_one
      (by norm_num : (41/50:ℝ)<59/50) nonzero box contact)
  apply real_three_leading_split hp above
  · intro κ P o s state chart
    exact (close state chart).elim
  · intro κ P o s state chart
    exact (close state chart).elim

end HlawkaSchatten.MiddlePrimal.BridgeCone.Late
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.BridgeCone.Late
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option Elab.async false


private theorem contact_290 {p : ℝ} (ha : (29/10:ℝ) ≤ p) (hb : p ≤ 3)
    (X : Triple) (box : ClosedCyclicBox (71339/100000) (4271/4000) (41/50) (59/50) X)
    (mean : averageOffDiagonal X=1) : 0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have h0 := ha
  rcases le_total p (349/120:ℝ) with stop | h10
  · exact moving290CellHull00To10Closed ⟨by simpa using h0,by simpa using stop⟩ X box mean
  rcases le_total p (35/12:ℝ) with stop | h20
  · exact moving290CellHull10To20Closed ⟨by simpa using h10,by simpa using stop⟩ X box mean
  rcases le_total p (1993/680:ℝ) with stop | h30
  · exact moving290CellHull20To30Closed ⟨by simpa using h20,by simpa using stop⟩ X box mean
  rcases le_total p (29989/10200:ℝ) with stop | h34
  · exact moving290CellHull30To34Closed ⟨by simpa using h30,by simpa using stop⟩ X box mean
  rcases le_total p (30271/10200:ℝ) with stop | h40
  · exact moving290CellHull34To40Closed ⟨by simpa using h34,by simpa using stop⟩ X box mean
  have stop := hb
  · exact moving290CellHull40To49Closed ⟨by simpa using h40,by simpa using stop⟩ X box mean

theorem solution : ∀ p : ℝ, (29/10:ℝ) ≤ p → p ≤ 3 →
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p lo hi
  exact real_of_contact_and_budgets lo hi (Hlawka290.frame_290_bounds p lo hi)
    (contact_290 lo hi)
    (@HlawkaCompactWeight00.budget)
    (@HlawkaCompactWeight01.budget)
    (@HlawkaCompactWeight02.budget)
    (@HlawkaCompactWeight03.budget)
    (@HlawkaCompactWeight04.budget)
    (@HlawkaCompactWeight05.budget)
    (@HlawkaCompactWeight06.budget)
    (@HlawkaCompactWeight07.budget)
    (@HlawkaCompactWeight08.budget)
    (@HlawkaCompactWeight09.budget)
    (@HlawkaCompactWeight10.budget)
    (@HlawkaCompactWeight11.budget)
    (@HlawkaCompactWeight12.budget)
    (@HlawkaCompactWeight13.budget)
    (@HlawkaCompactWeight14.budget)

#print axioms solution
